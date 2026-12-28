#define CY_CONFIG_REQUEST_ACK_RETENTION_us 7000000LL
#include <cy.c> // NOLINT(bugprone-suspicious-include)
#include <unity.h>
#include "guarded_heap.h"
#include "message.h"
#include <stddef.h>
#include <string.h>

typedef struct
{
    cy_platform_t        platform;
    cy_platform_vtable_t vtable;
    cy_t                 cy;
    guarded_heap_t       heap;

    size_t fail_size;
    size_t fail_size_skip;  // Matching allocations to let through before failing; both promotion allocations
    size_t fail_size_count; // are the same size, so failing only the second one requires a skip.

    cy_us_t   now;
    uint64_t  random_state;
    cy_err_t  unicast_send_result;
    size_t    unicast_send_count;
    cy_lane_t last_lane;
    cy_us_t   last_deadline;
    byte_t    last_unicast[HEADER_BYTES];
    size_t    last_unicast_size;

    size_t    async_error_count;
    cy_err_t  last_async_error;
    cy_diag_t diag;
} fixture_t;

typedef struct
{
    size_t   count;
    bool     last_done;
    cy_err_t last_error;
} callback_capture_t;

typedef struct
{
    cy_future_t base;
} dummy_publish_future_t;

static size_t g_dummy_publish_dispose_count = 0U; // NOLINT(*-non-const-global-variables)

static_assert(sizeof(response_log_t) != sizeof(rxlog_block_t), "size-keyed OOM injection is ambiguous");

static void* fixture_realloc(cy_platform_t* const platform, void* const ptr, const size_t size)
{
    fixture_t* const self = (fixture_t*)platform;
    if ((ptr == NULL) && (size > 0U)) {
        if ((self->fail_size_count > 0U) && (self->fail_size == size)) {
            if (self->fail_size_skip > 0U) {
                self->fail_size_skip--;
            } else {
                self->fail_size_count--;
                return NULL;
            }
        }
    }
    return guarded_heap_realloc(&self->heap, ptr, size);
}

static cy_us_t fixture_now(cy_platform_t* const platform) { return ((fixture_t*)platform)->now; }

static uint64_t fixture_random(cy_platform_t* const platform)
{
    fixture_t* const self = (fixture_t*)platform;
    self->random_state += UINT64_C(0x9E3779B97F4A7C15);
    return self->random_state;
}

static void fixture_unicast_extent_set(cy_platform_t* const platform, const size_t extent)
{
    (void)platform;
    (void)extent;
}

static cy_err_t fixture_spin(cy_platform_t* const platform, const cy_us_t deadline)
{
    (void)platform;
    (void)deadline;
    return CY_OK;
}

static cy_err_t fixture_unicast_send(cy_platform_t* const   platform,
                                     const cy_lane_t* const lane,
                                     const cy_us_t          deadline,
                                     const cy_bytes_t       message)
{
    fixture_t* const self = (fixture_t*)platform;
    self->unicast_send_count++;
    if (lane != NULL) {
        self->last_lane = *lane;
    } else {
        memset(&self->last_lane, 0, sizeof(self->last_lane));
    }
    self->last_deadline     = deadline;
    self->last_unicast_size = 0U;
    memset(self->last_unicast, 0, sizeof(self->last_unicast));
    for (const cy_bytes_t* seg = &message; seg != NULL; seg = seg->next) {
        if ((seg->size > 0U) && (seg->data != NULL) && (self->last_unicast_size < sizeof(self->last_unicast))) {
            const size_t copy_size = smaller(seg->size, sizeof(self->last_unicast) - self->last_unicast_size);
            memcpy(&self->last_unicast[self->last_unicast_size], seg->data, copy_size);
            self->last_unicast_size += copy_size;
        }
    }
    return self->unicast_send_result;
}

static void fixture_diag_async_error(cy_diag_t* const  diag,
                                     cy_topic_t* const topic,
                                     const cy_err_t    error,
                                     const uint16_t    line_number)
{
    (void)topic;
    (void)line_number;
    fixture_t* const self = (fixture_t*)diag->user_context.ptr[0];
    self->async_error_count++;
    self->last_async_error = error;
}

static const cy_diag_vtable_t fixture_diag_vtable = {
    .async_error = fixture_diag_async_error,
};

static void fixture_init(fixture_t* const self)
{
    memset(self, 0, sizeof(*self));
    guarded_heap_init(&self->heap, UINT64_C(0xD9A1F26E3984C57B));
    self->platform.vtable             = &self->vtable;
    self->platform.subject_id_modulus = (uint32_t)CY_SUBJECT_ID_MODULUS_16bit;
    self->platform.cy                 = &self->cy;
    self->vtable.realloc              = fixture_realloc;
    self->vtable.unicast              = fixture_unicast_send;
    self->vtable.unicast_extent_set   = fixture_unicast_extent_set;
    self->vtable.spin                 = fixture_spin;
    self->vtable.now                  = fixture_now;
    self->vtable.random               = fixture_random;
    self->cy.platform                 = &self->platform;
    self->diag = (cy_diag_t){ .next = NULL, .user_context = CY_USER_CONTEXT_EMPTY, .vtable = &fixture_diag_vtable };
    self->diag.user_context.ptr[0] = self;
    cy_diag_add(&self->cy, &self->diag);
    olga_init(&self->cy.olga, &self->cy, olga_now);
    self->cy.ack_baseline_timeout = ACK_BASELINE_DEFAULT_TIMEOUT_us;
    self->cy.ack_timeout_max      = ACK_TIMEOUT_MAX_DEFAULT_us;
    self->now                     = 10000;
    self->random_state            = UINT64_C(0x123456789ABCDEF0);
    self->unicast_send_result     = CY_OK;
    self->last_async_error        = CY_OK;
    self->last_deadline           = BIG_BANG;
    self->last_unicast_size       = 0U;
    self->async_error_count       = 0U;
}

static void fixture_fail_alloc_size_after(fixture_t* const self,
                                          const size_t     size,
                                          const size_t     skip,
                                          const size_t     count)
{
    self->fail_size       = size;
    self->fail_size_skip  = skip;
    self->fail_size_count = count;
}

static void fixture_fail_alloc_size(fixture_t* const self, const size_t size, const size_t count)
{
    fixture_fail_alloc_size_after(self, size, 0U, count);
}

static void fixture_advance_to(fixture_t* const self, const cy_us_t now)
{
    self->now = now;
    (void)olga_spin(&self->cy.olga);
}

static void fixture_assert_clean(const fixture_t* const self)
{
    TEST_ASSERT_EQUAL_size_t(0U, guarded_heap_allocated_fragments(&self->heap));
    TEST_ASSERT_EQUAL_size_t(0U, guarded_heap_allocated_bytes(&self->heap));
    TEST_ASSERT_EQUAL_size_t(0U, cy_test_message_live_count());
}

static void assert_message_counters(const size_t destroyed, const size_t live)
{
    TEST_ASSERT_EQUAL_size_t(destroyed, cy_test_message_destroy_count());
    TEST_ASSERT_EQUAL_size_t(live, cy_test_message_live_count());
}

static cy_message_ts_t make_message(fixture_t* const self, const cy_us_t ts, const byte_t marker)
{
    const byte_t        payload[3] = { marker, (byte_t)(marker + 1U), (byte_t)(marker + 2U) };
    cy_message_t* const msg        = cy_test_message_make(&self->heap, payload, sizeof(payload));
    TEST_ASSERT_NOT_NULL(msg);
    cy_message_ts_t out = { .timestamp = ts, .content = msg };
    return out;
}

static cy_lane_t make_lane(const uint64_t remote_id)
{
    cy_lane_t lane = { 0 };
    lane.id        = remote_id;
    lane.prio      = cy_prio_nominal;
    memcpy(lane.ctx.state, &lane.id, smaller(sizeof(lane.ctx.state), sizeof(lane.id)));
    return lane;
}

static request_future_t* make_request_future(fixture_t* const  fixture,
                                             cy_topic_t* const topic,
                                             const uint64_t    key,
                                             const cy_us_t     liveness_timeout)
{
    memset(topic, 0, sizeof(*topic));
    topic->cy                   = &fixture->cy;
    request_future_t* const out = future_new(&fixture->cy, &request_future_vtable, sizeof(request_future_t));
    TEST_ASSERT_NOT_NULL(out);
    out->topic                           = topic;
    out->liveness_timeout                = liveness_timeout;
    out->last_response.message.timestamp = BIG_BANG;
    out->last_response.message.content   = NULL;
    const bool insert_ok                 = future_index_insert(&out->base, &topic->request_futures_by_tag, key);
    TEST_ASSERT_TRUE(insert_ok);
    future_deadline_arm(&out->base, fixture->now + liveness_timeout);
    return out;
}

static request_future_t* make_indexed_request_future(fixture_t* const  fixture,
                                                     cy_topic_t* const topic,
                                                     const uint64_t    key,
                                                     const cy_us_t     liveness_timeout,
                                                     const uint64_t    topic_hash)
{
    request_future_t* const out     = make_request_future(fixture, topic, key, liveness_timeout);
    topic->hash                     = topic_hash;
    const cy_tree_t* const inserted = cavl2_find_or_insert(
      &fixture->cy.topics_by_hash, &topic->hash, cavl_comp_topic_hash, topic, cavl2_trivial_factory);
    TEST_ASSERT_EQUAL_PTR(&topic->index_hash, inserted);
    return out;
}

static void unindex_request_topic(fixture_t* const fixture, cy_topic_t* const topic)
{
    cavl2_remove_if(&fixture->cy.topics_by_hash, &topic->index_hash);
}

static bool dummy_publish_done(const cy_future_t* const base)
{
    (void)base;
    return false;
}

static cy_err_t dummy_publish_error(const cy_future_t* const base)
{
    (void)base;
    return CY_OK;
}

static void dummy_publish_timeout(cy_future_t* const base, const cy_us_t scheduled, const cy_us_t now)
{
    (void)base;
    (void)scheduled;
    (void)now;
}

static void dummy_publish_dispose(cy_future_t* const base)
{
    g_dummy_publish_dispose_count++;
    mem_free(base->cy, base);
}

static const cy_future_vtable_t dummy_publish_vtable = {
    .done    = dummy_publish_done,
    .error   = dummy_publish_error,
    .timeout = dummy_publish_timeout,
    .dispose = dummy_publish_dispose,
};

static cy_future_t* dummy_publish_new(cy_t* const cy)
{
    dummy_publish_future_t* const out = future_new(cy, &dummy_publish_vtable, sizeof(dummy_publish_future_t));
    TEST_ASSERT_NOT_NULL(out);
    return &out->base;
}

// The future is NULL if the request is gone.
static bool respond_with_timeout(fixture_t* const        fixture,
                                 cy_topic_t* const       topic,
                                 request_future_t* const fut,
                                 const uint64_t          message_tag,
                                 const uint64_t          remote_id,
                                 const uint64_t          seqno,
                                 const bool              reliable,
                                 const byte_t            log_timeout)
{
    const cy_message_ts_t msg = make_message(fixture, fixture->now, (byte_t)seqno);
    const bool out = on_response(topic, fut, message_tag, seqno, log_timeout, msg, reliable, make_lane(remote_id));
    cy_message_refcount_dec(msg.content);
    return out;
}

static bool respond(fixture_t* const        fixture,
                    request_future_t* const fut,
                    const uint64_t          remote_id,
                    const uint64_t          seqno,
                    const bool              reliable)
{
    return respond_with_timeout(fixture, fut->topic, fut, fut->base.key, remote_id, seqno, reliable, 0U);
}

// The fixture drives olga directly and never runs poll(), so nothing is released for us.
static void reap_responses(const fixture_t* const fixture, cy_topic_t* const topic, const cy_us_t now)
{
    for (size_t i = 0U; (i < 100000U) && !rxlog_is_empty(&topic->request_log); i++) {
        rxlog_clean(&fixture->cy, &topic->request_log, now);
    }
}

// How long the responses with the zero log-timeout are remembered.
#define RESPONSE_LIFETIME_us ((2 * MEGA) + CY_CONFIG_TRANSIT_MAX_us)

static cy_breadcrumb_t make_test_breadcrumb(const fixture_t* const fixture,
                                            const uint64_t         remote_id,
                                            const cy_prio_t        priority,
                                            const uint64_t         topic_hash,
                                            const uint64_t         message_tag,
                                            const uint64_t         seqno)
{
    return (cy_breadcrumb_t){
        .cy          = (cy_t*)&fixture->cy,
        .priority    = priority,
        .remote_id   = remote_id,
        .topic_hash  = topic_hash,
        .message_tag = message_tag,
        .seqno       = seqno,
        .unicast_ctx = make_lane(remote_id).ctx,
    };
}

static cy_message_t* make_response_control_message(fixture_t* const fixture,
                                                   const byte_t     type,
                                                   const byte_t     tag,
                                                   const uint64_t   seqno,
                                                   const uint64_t   topic_hash,
                                                   const uint64_t   message_tag)
{
    TEST_ASSERT_TRUE(seqno <= SEQNO40_MASK);
    byte_t wire[HEADER_BYTES] = { type, tag };
    (void)serialize_u40(&wire[2], seqno);
    wire[7] = (type == header_rsp_rel) ? 0xFFU : 0U; // The log-timeout is the maximum; the reserved bits are ignored.
    (void)serialize_u64(&wire[8], topic_hash);
    (void)serialize_u64(&wire[16], message_tag);
    return cy_test_message_make(&fixture->heap, wire, sizeof(wire));
}

static void dispatch_response_control(fixture_t* const fixture,
                                      const byte_t     type,
                                      const byte_t     tag,
                                      const uint64_t   seqno,
                                      const uint64_t   topic_hash,
                                      const uint64_t   message_tag,
                                      const uint64_t   remote_id,
                                      const cy_us_t    timestamp,
                                      const bool       multicast)
{
    cy_message_t* const msg = make_response_control_message(fixture, type, tag, seqno, topic_hash, message_tag);
    TEST_ASSERT_NOT_NULL(msg);
    cy_message_ts_t message = { .timestamp = timestamp, .content = msg };
    const cy_lane_t lane    = make_lane(remote_id);
    if (multicast) {
        const uint32_t      subject_id   = 1U;
        cy_subject_reader_t broad_reader = { .subject_id = 2U };
        fixture->cy.broad_reader         = &broad_reader;
        cy_on_message(&fixture->platform, lane, &subject_id, message);
        fixture->cy.broad_reader = NULL;
    } else {
        cy_on_message(&fixture->platform, lane, NULL, message);
    }
}

static void request_callback(cy_future_t* const fut)
{
    callback_capture_t* const cap = (callback_capture_t*)cy_future_context(fut).ptr[0];
    TEST_ASSERT_NOT_NULL(cap);
    cap->count++;
    cap->last_done  = cy_future_done(fut);
    cap->last_error = cy_future_error(fut);
}

static void test_respond_argument_validation(void)
{
    fixture_t fixture;
    fixture_init(&fixture);

    const cy_bytes_t ok  = { .size = 0U, .data = NULL, .next = NULL };
    const cy_bytes_t bad = { .size = 4U, .data = NULL, .next = NULL };
    cy_breadcrumb_t  breadcrumb =
      make_test_breadcrumb(&fixture, UINT64_C(0xAA00), cy_prio_nominal, UINT64_C(0x1234), UINT64_C(0x5678), 11U);

    TEST_ASSERT_EQUAL_INT(CY_ERR_ARGUMENT, cy_respond(NULL, fixture.now + 1, ok));
    TEST_ASSERT_EQUAL_INT(CY_ERR_ARGUMENT, cy_respond(&breadcrumb, -1, ok));

    cy_breadcrumb_t invalid = breadcrumb;
    invalid.cy              = NULL;
    TEST_ASSERT_EQUAL_INT(CY_ERR_ARGUMENT, cy_respond(&invalid, fixture.now + 1, ok));

    invalid = breadcrumb;
    {
        const uint8_t bad_priority = UINT8_MAX;
        memset(&invalid.priority, 0, sizeof(invalid.priority));
        memcpy(&invalid.priority, &bad_priority, sizeof(bad_priority));
    }
    TEST_ASSERT_EQUAL_INT(CY_ERR_ARGUMENT, cy_respond(&invalid, fixture.now + 1, ok));
    TEST_ASSERT_EQUAL_size_t(0U, fixture.unicast_send_count);
    TEST_ASSERT_EQUAL_UINT64(11U, invalid.seqno);

    TEST_ASSERT_EQUAL_INT(CY_ERR_ARGUMENT, cy_respond(&breadcrumb, fixture.now + 1, bad));
    TEST_ASSERT_EQUAL_size_t(0U, fixture.unicast_send_count);
    TEST_ASSERT_EQUAL_UINT64(11U, breadcrumb.seqno);

    TEST_ASSERT_EQUAL_INT(CY_OK, cy_respond(&breadcrumb, fixture.now + 2, ok));
    TEST_ASSERT_EQUAL_size_t(1U, fixture.unicast_send_count);
    TEST_ASSERT_EQUAL_UINT64(12U, breadcrumb.seqno);
    TEST_ASSERT_EQUAL_UINT8(header_rsp_be, fixture.last_unicast[0]);
    TEST_ASSERT_EQUAL_UINT64(11U, deserialize_u40(&fixture.last_unicast[2]));

    fixture_assert_clean(&fixture);
}

static void test_respond_reliable_argument_validation(void)
{
    fixture_t fixture;
    fixture_init(&fixture);

    const cy_bytes_t ok  = { .size = 0U, .data = NULL, .next = NULL };
    const cy_bytes_t bad = { .size = 1U, .data = NULL, .next = NULL };
    TEST_ASSERT_NULL(cy_respond_reliable(NULL, fixture.now + 1, ok));

    cy_breadcrumb_t invalid = { 0 };
    TEST_ASSERT_NULL(cy_respond_reliable(&invalid, fixture.now + 1, ok));
    invalid.cy = &fixture.cy;
    TEST_ASSERT_NULL(cy_respond_reliable(&invalid, -1, ok));
    TEST_ASSERT_NULL(cy_respond_reliable(&invalid, fixture.now + 1, bad));
    memset(&invalid.priority, 0, sizeof(invalid.priority));
    {
        const uint8_t bad_priority = UINT8_MAX;
        memcpy(&invalid.priority, &bad_priority, sizeof(bad_priority));
    }
    TEST_ASSERT_NULL(cy_respond_reliable(&invalid, fixture.now + 1, ok));

    fixture_assert_clean(&fixture);
}

static void test_respond_reliable_initial_send_failure_returns_null(void)
{
    fixture_t fixture;
    fixture_init(&fixture);
    fixture.unicast_send_result = CY_ERR_MEDIA;

    cy_breadcrumb_t breadcrumb =
      make_test_breadcrumb(&fixture, UINT64_C(0xAA01), cy_prio_exceptional, UINT64_C(0x1234), UINT64_C(0x5678), 0U);
    const cy_bytes_t msg = { .size = 1U, .data = "A", .next = NULL };
    TEST_ASSERT_NULL(cy_respond_reliable(&breadcrumb, fixture.now + (10 * KILO), msg));
    TEST_ASSERT_EQUAL_size_t(1U, fixture.unicast_send_count);
    TEST_ASSERT_EQUAL_UINT64(1U, breadcrumb.seqno);
    TEST_ASSERT_NULL(fixture.cy.respond_futures_by_tag);

    fixture_assert_clean(&fixture);
}

static void test_respond_reliable_ack_success(void)
{
    fixture_t fixture;
    fixture_init(&fixture);

    const uint64_t  remote_id   = UINT64_C(0xAA02);
    const uint64_t  topic_hash  = UINT64_C(0x1122334455667788);
    const uint64_t  message_tag = UINT64_C(0x8877665544332211);
    cy_breadcrumb_t breadcrumb =
      make_test_breadcrumb(&fixture, remote_id, cy_prio_exceptional, topic_hash, message_tag, 3U);
    const cy_bytes_t msg = { .size = 1U, .data = "B", .next = NULL };

    cy_future_t* const fut = cy_respond_reliable(&breadcrumb, fixture.now + (80 * KILO), msg);
    TEST_ASSERT_NOT_NULL(fut);
    TEST_ASSERT_EQUAL_UINT64(4U, breadcrumb.seqno);
    TEST_ASSERT_EQUAL_size_t(1U, fixture.unicast_send_count);
    TEST_ASSERT_EQUAL_UINT8(header_rsp_rel, fixture.last_unicast[0]);
    TEST_ASSERT_EQUAL_UINT64(3U, deserialize_u40(&fixture.last_unicast[2]));
    const byte_t tag = fixture.last_unicast[1];

    dispatch_response_control(
      &fixture, (byte_t)header_rsp_ack, tag, 3U, topic_hash, message_tag, remote_id, fixture.now + 1, false);
    TEST_ASSERT_TRUE(cy_future_done(fut));
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_future_error(fut));
    cy_future_destroy(fut);

    fixture_assert_clean(&fixture);
}

static void test_respond_reliable_nack_failure(void)
{
    fixture_t fixture;
    fixture_init(&fixture);

    const uint64_t  remote_id   = UINT64_C(0xAA03);
    const uint64_t  topic_hash  = UINT64_C(0x1010);
    const uint64_t  message_tag = UINT64_C(0x2020);
    cy_breadcrumb_t breadcrumb =
      make_test_breadcrumb(&fixture, remote_id, cy_prio_exceptional, topic_hash, message_tag, 9U);
    const cy_bytes_t msg = { .size = 1U, .data = "C", .next = NULL };

    cy_future_t* const fut = cy_respond_reliable(&breadcrumb, fixture.now + (80 * KILO), msg);
    TEST_ASSERT_NOT_NULL(fut);
    const byte_t tag = fixture.last_unicast[1];

    dispatch_response_control(
      &fixture, (byte_t)header_rsp_nack, tag, 9U, topic_hash, message_tag, remote_id, fixture.now + 1, false);
    TEST_ASSERT_TRUE(cy_future_done(fut));
    TEST_ASSERT_EQUAL_INT(CY_ERR_NACK, cy_future_error(fut));
    cy_future_destroy(fut);

    fixture_assert_clean(&fixture);
}

static void test_respond_reliable_timeout_failure(void)
{
    fixture_t fixture;
    fixture_init(&fixture);

    cy_breadcrumb_t breadcrumb =
      make_test_breadcrumb(&fixture, UINT64_C(0xAA04), cy_prio_exceptional, UINT64_C(0x3030), UINT64_C(0x4040), 0U);
    const cy_bytes_t msg = { .size = 1U, .data = "D", .next = NULL };

    const cy_us_t      deadline = fixture.now + (8 * KILO); // one-shot
    cy_future_t* const fut      = cy_respond_reliable(&breadcrumb, deadline, msg);
    TEST_ASSERT_NOT_NULL(fut);
    TEST_ASSERT_EQUAL_size_t(1U, fixture.unicast_send_count);
    fixture_advance_to(&fixture, deadline + 1);
    TEST_ASSERT_TRUE(cy_future_done(fut));
    TEST_ASSERT_EQUAL_INT(CY_ERR_DELIVERY, cy_future_error(fut));
    TEST_ASSERT_EQUAL_size_t(1U, fixture.unicast_send_count);
    cy_future_destroy(fut);

    fixture_assert_clean(&fixture);
}

static void test_respond_reliable_retransmit_then_ack(void)
{
    fixture_t fixture;
    fixture_init(&fixture);

    const cy_prio_t    prio       = cy_prio_exceptional;
    const cy_us_t      ack_to     = derive_ack_timeout(&fixture.cy, prio, fixture.cy.ack_timeout_max);
    const uint64_t     remote_id  = UINT64_C(0xAA05);
    const uint64_t     hash       = UINT64_C(0x5050);
    const uint64_t     msg_tag    = UINT64_C(0x6060);
    cy_breadcrumb_t    breadcrumb = make_test_breadcrumb(&fixture, remote_id, prio, hash, msg_tag, 2U);
    const cy_bytes_t   msg        = { .size = 1U, .data = "E", .next = NULL };
    const cy_us_t      deadline   = fixture.now + (5 * ack_to);
    cy_future_t* const fut        = cy_respond_reliable(&breadcrumb, deadline, msg);
    TEST_ASSERT_NOT_NULL(fut);
    TEST_ASSERT_EQUAL_size_t(1U, fixture.unicast_send_count);
    const byte_t tag = fixture.last_unicast[1];

    fixture_advance_to(&fixture, fixture.now + ack_to + 1);
    TEST_ASSERT_FALSE(cy_future_done(fut));
    TEST_ASSERT_EQUAL_size_t(2U, fixture.unicast_send_count);
    TEST_ASSERT_EQUAL_UINT8(header_rsp_rel, fixture.last_unicast[0]);

    dispatch_response_control(&fixture, (byte_t)header_rsp_ack, tag, 2U, hash, msg_tag, remote_id, fixture.now, false);
    TEST_ASSERT_TRUE(cy_future_done(fut));
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_future_error(fut));
    cy_future_destroy(fut);

    fixture_assert_clean(&fixture);
}

static void test_respond_reliable_cancel_ignores_late_ack(void)
{
    fixture_t fixture;
    fixture_init(&fixture);

    const uint64_t   remote_id  = UINT64_C(0xAA06);
    const uint64_t   hash       = UINT64_C(0x7070);
    const uint64_t   msg_tag    = UINT64_C(0x8080);
    cy_breadcrumb_t  breadcrumb = make_test_breadcrumb(&fixture, remote_id, cy_prio_exceptional, hash, msg_tag, 4U);
    const cy_bytes_t msg        = { .size = 1U, .data = "F", .next = NULL };

    cy_future_t* const fut = cy_respond_reliable(&breadcrumb, fixture.now + (100 * KILO), msg);
    TEST_ASSERT_NOT_NULL(fut);
    const byte_t tag = fixture.last_unicast[1];
    cy_future_destroy(fut);
    TEST_ASSERT_NULL(fixture.cy.respond_futures_by_tag);

    dispatch_response_control(
      &fixture, (byte_t)header_rsp_ack, tag, 4U, hash, msg_tag, remote_id, fixture.now + 1, false);
    TEST_ASSERT_NULL(fixture.cy.respond_futures_by_tag);
    fixture_assert_clean(&fixture);
}

static void test_respond_reliable_mismatched_ack_ignored(void)
{
    fixture_t fixture;
    fixture_init(&fixture);

    const uint64_t   remote_id  = UINT64_C(0xAA07);
    const uint64_t   hash       = UINT64_C(0x9090);
    const uint64_t   msg_tag    = UINT64_C(0xA0A0);
    cy_breadcrumb_t  breadcrumb = make_test_breadcrumb(&fixture, remote_id, cy_prio_exceptional, hash, msg_tag, 5U);
    const cy_bytes_t msg        = { .size = 1U, .data = "G", .next = NULL };

    cy_future_t* const fut = cy_respond_reliable(&breadcrumb, fixture.now + (80 * KILO), msg);
    TEST_ASSERT_NOT_NULL(fut);
    const byte_t tag = fixture.last_unicast[1];

    dispatch_response_control(
      &fixture, (byte_t)header_rsp_ack, tag, 5U, hash, msg_tag, remote_id + 1U, fixture.now + 1, false);
    TEST_ASSERT_FALSE(cy_future_done(fut));

    dispatch_response_control(
      &fixture, (byte_t)header_rsp_ack, tag, 5U, hash, msg_tag, remote_id, fixture.now + 2, false);
    TEST_ASSERT_TRUE(cy_future_done(fut));
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_future_error(fut));
    cy_future_destroy(fut);

    fixture_assert_clean(&fixture);
}

static void test_respond_reliable_ack_match_field_mismatch_keeps_future_pending(void)
{
    fixture_t fixture;
    fixture_init(&fixture);

    const uint64_t   remote_id  = UINT64_C(0xAA07112233445566);
    const uint64_t   hash       = UINT64_C(0x1122334455667788);
    const uint64_t   msg_tag    = UINT64_C(0x8877665544332211);
    const uint64_t   seqno      = UINT64_C(0x123456789A);
    cy_breadcrumb_t  breadcrumb = make_test_breadcrumb(&fixture, remote_id, cy_prio_exceptional, hash, msg_tag, seqno);
    const cy_bytes_t msg        = { .size = 1U, .data = "Z", .next = NULL };

    cy_future_t* const fut_base = cy_respond_reliable(&breadcrumb, fixture.now + (80 * KILO), msg);
    TEST_ASSERT_NOT_NULL(fut_base);
    respond_future_t* const fut = (respond_future_t*)fut_base;
    const byte_t            tag = fixture.last_unicast[1];

    const uint64_t original_remote_id   = fut->breadcrumb.remote_id;
    const uint64_t original_message_tag = fut->breadcrumb.message_tag;
    const uint64_t original_topic_hash  = fut->breadcrumb.topic_hash;
    const uint64_t original_seqno       = fut->breadcrumb.seqno;
    const byte_t   original_tag         = fut->tag;

    fut->breadcrumb.remote_id = original_remote_id ^ UINT64_C(1);
    dispatch_response_control(
      &fixture, (byte_t)header_rsp_ack, tag, seqno, hash, msg_tag, remote_id, fixture.now + 1, false);
    TEST_ASSERT_FALSE(cy_future_done(fut_base));
    fut->breadcrumb.remote_id = original_remote_id;

    fut->breadcrumb.message_tag = original_message_tag ^ UINT64_C(1);
    dispatch_response_control(
      &fixture, (byte_t)header_rsp_ack, tag, seqno, hash, msg_tag, remote_id, fixture.now + 2, false);
    TEST_ASSERT_FALSE(cy_future_done(fut_base));
    fut->breadcrumb.message_tag = original_message_tag;

    fut->breadcrumb.topic_hash = original_topic_hash ^ UINT64_C(1);
    dispatch_response_control(
      &fixture, (byte_t)header_rsp_ack, tag, seqno, hash, msg_tag, remote_id, fixture.now + 3, false);
    TEST_ASSERT_FALSE(cy_future_done(fut_base));
    fut->breadcrumb.topic_hash = original_topic_hash;

    fut->breadcrumb.seqno = (original_seqno + 1U) & SEQNO40_MASK;
    dispatch_response_control(
      &fixture, (byte_t)header_rsp_ack, tag, seqno, hash, msg_tag, remote_id, fixture.now + 4, false);
    TEST_ASSERT_FALSE(cy_future_done(fut_base));
    fut->breadcrumb.seqno = original_seqno;

    fut->tag = (original_tag == 0xFFU) ? 0xFEU : (byte_t)(original_tag + 1U);
    dispatch_response_control(
      &fixture, (byte_t)header_rsp_ack, tag, seqno, hash, msg_tag, remote_id, fixture.now + 5, false);
    TEST_ASSERT_FALSE(cy_future_done(fut_base));
    fut->tag = original_tag;

    dispatch_response_control(
      &fixture, (byte_t)header_rsp_ack, tag, seqno, hash, msg_tag, remote_id, fixture.now + 6, false);
    TEST_ASSERT_TRUE(cy_future_done(fut_base));
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_future_error(fut_base));
    cy_future_destroy(fut_base);

    fixture_assert_clean(&fixture);
}

static void test_respond_reliable_key_collision_increments_tag(void)
{
    fixture_t fixture;
    fixture_init(&fixture);

    const uint64_t   remote_id    = UINT64_C(0xAA08);
    const uint64_t   hash         = UINT64_C(0xB0B0);
    const uint64_t   response_key = UINT64_C(0xC0C0);
    cy_breadcrumb_t  b1  = make_test_breadcrumb(&fixture, remote_id, cy_prio_exceptional, hash, response_key, 0U);
    cy_breadcrumb_t  b2  = make_test_breadcrumb(&fixture, remote_id, cy_prio_exceptional, hash, response_key, 0U);
    const cy_bytes_t msg = { .size = 1U, .data = "H", .next = NULL };

    cy_future_t* const fut1 = cy_respond_reliable(&b1, fixture.now + (80 * KILO), msg);
    TEST_ASSERT_NOT_NULL(fut1);
    const byte_t tag1 = fixture.last_unicast[1];

    cy_future_t* const fut2 = cy_respond_reliable(&b2, fixture.now + (80 * KILO), msg);
    TEST_ASSERT_NOT_NULL(fut2);
    const byte_t tag2 = fixture.last_unicast[1];
    TEST_ASSERT_TRUE(tag1 != tag2);
    TEST_ASSERT_EQUAL_UINT64(1U, b1.seqno);
    TEST_ASSERT_EQUAL_UINT64(1U, b2.seqno);

    dispatch_response_control(
      &fixture, (byte_t)header_rsp_ack, tag1, 0U, hash, response_key, remote_id, fixture.now + 1, false);
    TEST_ASSERT_TRUE(cy_future_done(fut1));
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_future_error(fut1));

    dispatch_response_control(
      &fixture, (byte_t)header_rsp_ack, tag2, 0U, hash, response_key, remote_id, fixture.now + 2, false);
    TEST_ASSERT_TRUE(cy_future_done(fut2));
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_future_error(fut2));

    cy_future_destroy(fut1);
    cy_future_destroy(fut2);
    fixture_assert_clean(&fixture);
}

static void test_respond_reliable_multicast_ack_rejected(void)
{
    fixture_t fixture;
    fixture_init(&fixture);

    const uint64_t   remote_id  = UINT64_C(0xAA09);
    const uint64_t   hash       = UINT64_C(0xD0D0);
    const uint64_t   msg_tag    = UINT64_C(0xE0E0);
    cy_breadcrumb_t  breadcrumb = make_test_breadcrumb(&fixture, remote_id, cy_prio_exceptional, hash, msg_tag, 1U);
    const cy_bytes_t msg        = { .size = 1U, .data = "I", .next = NULL };

    cy_future_t* const fut = cy_respond_reliable(&breadcrumb, fixture.now + (80 * KILO), msg);
    TEST_ASSERT_NOT_NULL(fut);
    const byte_t tag = fixture.last_unicast[1];

    dispatch_response_control(
      &fixture, (byte_t)header_rsp_ack, tag, 1U, hash, msg_tag, remote_id, fixture.now + 1, true);
    TEST_ASSERT_FALSE(cy_future_done(fut));
    dispatch_response_control(
      &fixture, (byte_t)header_rsp_ack, tag, 1U, hash, msg_tag, remote_id, fixture.now + 2, false);
    TEST_ASSERT_TRUE(cy_future_done(fut));
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_future_error(fut));
    cy_future_destroy(fut);

    fixture_assert_clean(&fixture);
}

static void test_message_refcount_primitives_destroy_once(void)
{
    fixture_t fixture;
    fixture_init(&fixture);

    const byte_t        payload[2] = { 0xAAU, 0xBBU };
    cy_message_t* const msg        = cy_test_message_make(&fixture.heap, payload, sizeof(payload));
    TEST_ASSERT_NOT_NULL(msg);
    TEST_ASSERT_EQUAL_UINT32(1U, msg->refcount);
    assert_message_counters(0U, 1U);

    cy_message_refcount_inc(NULL); // NULL-safe no-op.
    cy_message_refcount_dec(NULL); // NULL-safe no-op.
    TEST_ASSERT_EQUAL_UINT32(1U, msg->refcount);
    assert_message_counters(0U, 1U);

    cy_message_refcount_inc(msg);
    TEST_ASSERT_EQUAL_UINT32(2U, msg->refcount);
    assert_message_counters(0U, 1U);

    cy_message_refcount_dec(msg);
    TEST_ASSERT_EQUAL_UINT32(1U, msg->refcount);
    assert_message_counters(0U, 1U);

    cy_message_refcount_dec(msg);
    assert_message_counters(1U, 0U);
    fixture_assert_clean(&fixture);
}

static void test_on_response_best_effort_overwrite_and_callback(void)
{
    fixture_t fixture;
    fixture_init(&fixture);

    cy_topic_t         topic;
    request_future_t*  fut = make_request_future(&fixture, &topic, UINT64_C(1001), 25000);
    callback_capture_t cap = { 0 };
    cy_future_context_set(&fut->base, (cy_user_context_t){ { &cap } });
    cy_future_callback_set(&fut->base, request_callback);
    const size_t callback_base = cap.count;

    TEST_ASSERT_TRUE(respond(&fixture, fut, 42U, 7U, false));
    TEST_ASSERT_EQUAL_size_t(callback_base + 1U, cap.count);
    TEST_ASSERT_TRUE(cap.last_done);
    TEST_ASSERT_EQUAL_INT(CY_OK, cap.last_error);
    TEST_ASSERT_EQUAL_UINT64(1U, fut->response_count);
    TEST_ASSERT_EQUAL_UINT64(42U, fut->last_response.remote_id);
    TEST_ASSERT_EQUAL_UINT64(7U, fut->last_response.seqno);
    TEST_ASSERT_TRUE(future_deadline_armed(&fut->base));
    TEST_ASSERT_EQUAL_UINT32(1U, fut->last_response.message.content->refcount);
    assert_message_counters(0U, 1U);

    TEST_ASSERT_TRUE(respond(&fixture, fut, 99U, 0U, false));
    TEST_ASSERT_EQUAL_size_t(callback_base + 2U, cap.count);
    TEST_ASSERT_TRUE(cap.last_done);
    TEST_ASSERT_EQUAL_INT(CY_OK, cap.last_error);
    TEST_ASSERT_EQUAL_UINT64(2U, fut->response_count);
    TEST_ASSERT_EQUAL_UINT64(99U, fut->last_response.remote_id);
    TEST_ASSERT_EQUAL_UINT64(0U, fut->last_response.seqno);
    assert_message_counters(1U, 1U); // Overwrite destroys the first response.

    const cy_response_t moved = cy_response_move(&fut->base);
    TEST_ASSERT_NOT_NULL(moved.message.content);
    TEST_ASSERT_FALSE(cy_future_done(&fut->base));
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_future_error(&fut->base));
    cy_message_refcount_dec(moved.message.content);
    assert_message_counters(2U, 0U);

    TEST_ASSERT_TRUE(rxlog_is_empty(&topic.request_log)); // Best-effort responses are not retransmitted.
    cy_future_destroy(&fut->base);
    TEST_ASSERT_NULL(topic.request_futures_by_tag);
    assert_message_counters(2U, 0U);
    fixture_assert_clean(&fixture);
}

static void test_request_future_dispose_releases_last_response(void)
{
    for (int reliable = 0; reliable < 2; reliable++) {
        fixture_t fixture;
        fixture_init(&fixture);
        cy_test_message_reset_counters();
        cy_topic_t        topic;
        request_future_t* fut = make_request_future(&fixture, &topic, UINT64_C(1102), 20000);
        TEST_ASSERT_TRUE(respond(&fixture, fut, 88U, 9U, reliable != 0));
        assert_message_counters(0U, 1U);
        cy_future_destroy(&fut->base);
        TEST_ASSERT_NULL(topic.request_futures_by_tag);
        assert_message_counters(1U, 0U); // Released immediately even though the log outlives the future.
        TEST_ASSERT_EQUAL(reliable == 0, rxlog_is_empty(&topic.request_log));
        reap_responses(&fixture, &topic, fixture.now + RESPONSE_LIFETIME_us + 1);
        fixture_assert_clean(&fixture);
    }
}

// The order and the distance do not matter.
static void test_on_response_deduplication(void)
{
    static const uint64_t seqnos[] = { 100000U, 99999U, 5U, 0U, 1U, SEQNO40_MASK, 128U, 129U, 2U, SEQNO40_MASK - 1U };
    fixture_t             fixture;
    fixture_init(&fixture);
    cy_topic_t        topic;
    request_future_t* fut = make_request_future(&fixture, &topic, UINT64_C(1002), 20000);
    for (uint64_t remote_id = 1U; remote_id < 4U; remote_id++) {
        const uint64_t count = fut->response_count;
        for (size_t i = 0U; i < (sizeof(seqnos) / sizeof(seqnos[0])); i++) {
            TEST_ASSERT_TRUE(respond(&fixture, fut, remote_id, seqnos[i], true));
            TEST_ASSERT_EQUAL_UINT64(count + i + 1U, fut->response_count);
            for (size_t k = 0U; k <= i; k++) {
                TEST_ASSERT_TRUE(respond(&fixture, fut, remote_id, seqnos[k], true));
            }
            TEST_ASSERT_EQUAL_UINT64(count + i + 1U, fut->response_count);
        }
    }
    cy_future_destroy(&fut->base);
    reap_responses(&fixture, &topic, fixture.now + RESPONSE_LIFETIME_us + 1);
    fixture_assert_clean(&fixture);
}

// After the future is gone, the log answers, but nothing is added to it.
static void test_response_after_request_ack_seen_nack_unseen(void)
{
    fixture_t fixture;
    fixture_init(&fixture);

    const uint64_t    topic_hash  = UINT64_C(0x5150515051505150);
    const uint64_t    message_tag = UINT64_C(1003);
    const uint64_t    remote_id   = 555U;
    cy_topic_t        topic;
    request_future_t* fut = make_indexed_request_future(&fixture, &topic, message_tag, 20000, topic_hash);
    TEST_ASSERT_TRUE(respond(&fixture, fut, remote_id, 5U, true));
    TEST_ASSERT_TRUE(respond(&fixture, fut, remote_id + 1U, 0U, true));
    cy_future_destroy(&fut->base); // `fut` is freed here; only the log survives.
    TEST_ASSERT_NULL(topic.request_futures_by_tag);

    const struct
    {
        uint64_t remote_id;
        uint64_t seqno;
        uint64_t message_tag;
        byte_t   type;
        byte_t   reply; // Zero if none.
    } cases[] = {
        { remote_id, 5U, message_tag, header_rsp_rel, header_rsp_ack },
        { remote_id, 6U, message_tag, header_rsp_rel, header_rsp_nack },
        { remote_id, 4U, message_tag, header_rsp_rel, header_rsp_nack },
        { remote_id, 0U, message_tag, header_rsp_rel, header_rsp_nack },
        { remote_id, 5U, message_tag - 1U, header_rsp_rel, header_rsp_nack }, // Another request.
        { remote_id + 1U, 0U, message_tag, header_rsp_rel, header_rsp_ack },
        { remote_id + 1U, 1U, message_tag, header_rsp_rel, header_rsp_nack },
        { remote_id + 1U, 0U, message_tag + 1U, header_rsp_rel, header_rsp_nack },
        { remote_id + 2U, 0U, message_tag, header_rsp_rel, header_rsp_nack }, // Never heard of it.
        { remote_id + 2U, 5U, message_tag, header_rsp_rel, header_rsp_nack },
        { remote_id, 5U, message_tag, header_rsp_be, 0U },
        { remote_id, 6U, message_tag, header_rsp_be, 0U },
    };
    const size_t fragments = guarded_heap_allocated_fragments(&fixture.heap);
    for (size_t round = 0U; round < 3U; round++) {
        for (size_t i = 0U; i < (sizeof(cases) / sizeof(cases[0])); i++) {
            const size_t sent = fixture.unicast_send_count;
            dispatch_response_control(&fixture,
                                      cases[i].type,
                                      0x11U,
                                      cases[i].seqno,
                                      topic_hash,
                                      cases[i].message_tag,
                                      cases[i].remote_id,
                                      fixture.now,
                                      false);
            TEST_ASSERT_EQUAL_size_t(sent + ((cases[i].reply != 0U) ? 1U : 0U), fixture.unicast_send_count);
            if (cases[i].reply != 0U) {
                TEST_ASSERT_EQUAL_UINT8(cases[i].reply, fixture.last_unicast[0]);
            }
            TEST_ASSERT_EQUAL_size_t(fragments, guarded_heap_allocated_fragments(&fixture.heap));
        }
    }
    reap_responses(&fixture, &topic, fixture.now + (CY_CONFIG_TRANSIT_MAX_us) + (65536 * MEGA) + 1);
    unindex_request_topic(&fixture, &topic);
    fixture_assert_clean(&fixture);
}

// The most common case is one response per request. There must be no memory allocated for each of them.
static void test_first_responses_share_memory(void)
{
    enum
    {
        COUNT = 10000
    };
    static const uint64_t baselines[] = { 0U, 1000U, UINT64_MAX - 5000U };
    for (size_t b = 0U; b < (sizeof(baselines) / sizeof(baselines[0])); b++) {
        fixture_t fixture;
        fixture_init(&fixture);
        cy_topic_t topic;
        for (uint64_t i = 0U; i < COUNT; i++) {
            const uint64_t    tag  = baselines[b] + i;
            rxlog_set_t       log  = (i > 0U) ? topic.request_log : (rxlog_set_t){ 0 };
            request_future_t* fut  = make_request_future(&fixture, &topic, tag, 20000); // Resets the topic.
            topic.request_log      = log;
            topic.pub_tag_baseline = baselines[b];
            for (uint64_t remote_id = 0U; remote_id < 2U; remote_id++) {
                TEST_ASSERT_TRUE(respond(&fixture, fut, remote_id, 0U, true));
                TEST_ASSERT_TRUE(respond(&fixture, fut, remote_id, 0U, true));
            }
            TEST_ASSERT_EQUAL_UINT64(2U, fut->response_count);
            cy_future_destroy(&fut->base);
            TEST_ASSERT_TRUE(guarded_heap_allocated_fragments(&fixture.heap) <= 4U); // Two logs, one block each.
        }
        for (uint64_t i = 0U; i < COUNT; i++) {
            TEST_ASSERT_TRUE(respond_with_timeout(&fixture, &topic, NULL, baselines[b] + i, 1U, 0U, true, 0U));
            TEST_ASSERT_FALSE(respond_with_timeout(&fixture, &topic, NULL, baselines[b] + i, 2U, 0U, true, 0U));
            TEST_ASSERT_FALSE(respond_with_timeout(&fixture, &topic, NULL, baselines[b] + i, 1U, 1U, true, 0U));
        }
        reap_responses(&fixture, &topic, fixture.now + RESPONSE_LIFETIME_us + 1);
        fixture_assert_clean(&fixture);
    }
}

// Each block has its own expiration, so a long stream takes a constant amount of memory even if some of the responses
// never arrive. Without losses, there is only one block, plus the one for the first responses; best-effort responses
// close the gaps.
static void test_long_stream_reaches_steady_state(void)
{
    enum
    {
        ALL_RELIABLE,
        MIXED,
        LOSSY,
        MODE_COUNT
    };
    for (int mode = 0; mode < MODE_COUNT; mode++) {
        fixture_t fixture;
        fixture_init(&fixture);
        cy_topic_t        topic;
        request_future_t* fut        = make_request_future(&fixture, &topic, 1U, 20000);
        const cy_us_t     period     = MEGA / 10;
        const size_t      lifetime   = (size_t)(RESPONSE_LIFETIME_us / period);
        const uint64_t    iterations = 20 * (uint64_t)lifetime;
        for (uint64_t i = 0U; i < iterations; i++) {
            fixture.now += period;
            const bool special = ((i % RXLOG_BLOCK_BITS) == 50U) && (mode != ALL_RELIABLE);
            if (!special || (mode == MIXED)) {
                TEST_ASSERT_TRUE(respond(&fixture, fut, 7U, i, !special));
            }
            const size_t limit = 2U + ((mode == LOSSY) ? (2U * (lifetime / RXLOG_BLOCK_BITS)) : 0U);
            TEST_ASSERT_TRUE(cavl_count(topic.request_log.blocks) <= limit);
        }
        cy_future_destroy(&fut->base);
        reap_responses(&fixture, &topic, fixture.now + RESPONSE_LIFETIME_us + 1);
        fixture_assert_clean(&fixture);
    }
}

// Every copy prolongs the log, whether the request is pending or not.
static void test_response_expiration(void)
{
    static const uint64_t seqnos[] = { 0U, 1U, 1000U };
    for (size_t i = 0U; i < 3U; i++) {
        for (byte_t log_timeout = 0U; log_timeout < 16U; log_timeout++) {
            for (int pending = 0; pending < 2; pending++) {
                fixture_t fixture;
                fixture_init(&fixture);
                const cy_us_t     lifetime = rxlog_expiration(0, log_timeout);
                cy_topic_t        topic;
                request_future_t* fut = make_request_future(&fixture, &topic, 1U, 20000);
                TEST_ASSERT_TRUE(respond_with_timeout(&fixture, &topic, fut, 1U, 1U, seqnos[i], true, log_timeout));
                if (pending == 0) {
                    cy_future_destroy(&fut->base);
                    fut = NULL;
                }
                for (int k = 0; k < 10; k++) {
                    fixture.now += lifetime;
                    rxlog_clean(&fixture.cy, &topic.request_log, fixture.now);
                    TEST_ASSERT_TRUE(respond_with_timeout(&fixture, &topic, fut, 1U, 1U, seqnos[i], true, log_timeout));
                    TEST_ASSERT_TRUE((fut == NULL) || (fut->response_count == 1U));
                    // The time announced by a late copy may be shorter, which does not matter.
                    TEST_ASSERT_TRUE(respond_with_timeout(&fixture, &topic, fut, 1U, 1U, seqnos[i], true, 0U));
                }
                fixture.now += lifetime + 1;
                rxlog_clean(&fixture.cy, &topic.request_log, fixture.now);
                rxlog_clean(&fixture.cy, &topic.request_log, fixture.now);
                TEST_ASSERT_TRUE(rxlog_is_empty(&topic.request_log));
                TEST_ASSERT_FALSE(respond_with_timeout(&fixture, &topic, NULL, 1U, 1U, seqnos[i], true, 0U));
                if (fut != NULL) {
                    cy_future_destroy(&fut->base);
                }
                fixture_assert_clean(&fixture);
            }
        }
    }
}

// Every allocation failure is reported and leaves the request as if nothing had been received.
static void test_on_response_reliable_oom_stays_pending_silent(void)
{
    static const uint64_t seqnos[] = { 0U, 1U };
    for (size_t i = 0U; i < 2U; i++) {
        fixture_t fixture;
        fixture_init(&fixture);
        cy_topic_t         topic;
        request_future_t*  fut = make_request_future(&fixture, &topic, UINT64_C(1004), 20000);
        callback_capture_t cap = { 0 };
        cy_future_context_set(&fut->base, (cy_user_context_t){ { &cap } });
        cy_future_callback_set(&fut->base, request_callback);
        future_deadline_arm(&fut->base, fixture.now + 500000);
        const size_t  callback_base = cap.count;
        const cy_us_t deadline_base = fut->base.timeout.deadline;
        const size_t  sizes[]       = { sizeof(response_log_t), sizeof(rxlog_block_t) };
        for (size_t k = 0U; k < 2U; k++) {
            fixture_fail_alloc_size(&fixture, sizes[k], 1U);
            TEST_ASSERT_FALSE(respond(&fixture, fut, 1000U, seqnos[i], true));
            TEST_ASSERT_EQUAL_size_t(0U, fixture.fail_size_count); // the injection was consumed, not absorbed elsewhere
            TEST_ASSERT_EQUAL_size_t(callback_base, cap.count);
            TEST_ASSERT_EQUAL_INT64(deadline_base, fut->base.timeout.deadline);
            TEST_ASSERT_EQUAL_UINT64(0U, fut->response_count);
            TEST_ASSERT_NULL(topic.request_log.blocks);
            TEST_ASSERT_EQUAL_size_t(k + 1U, fixture.async_error_count);
            TEST_ASSERT_EQUAL_INT(CY_ERR_MEMORY, fixture.last_async_error);
            TEST_ASSERT_FALSE(cy_future_done(&fut->base));
            TEST_ASSERT_EQUAL_INT(CY_OK, cy_future_error(&fut->base));
        }
        fixture.now++;
        rxlog_clean(&fixture.cy, &topic.request_log, fixture.now);
        TEST_ASSERT_TRUE(rxlog_is_empty(&topic.request_log)); // The unused log is not retained.
        TEST_ASSERT_TRUE(respond(&fixture, fut, 1000U, seqnos[i], true));
        TEST_ASSERT_EQUAL_UINT64(1U, fut->response_count);
        cy_future_destroy(&fut->base);
        TEST_ASSERT_NULL(topic.request_futures_by_tag);
        reap_responses(&fixture, &topic, fixture.now + RESPONSE_LIFETIME_us + 1);
        fixture_assert_clean(&fixture);
    }
}

static void test_response_wire_reliable_oom_silent_then_retransmit(void)
{
    fixture_t fixture;
    fixture_init(&fixture);

    const uint64_t topic_hash  = UINT64_C(0xABCD123456789ABC);
    const uint64_t message_tag = UINT64_C(0x1122334455667788);
    const uint64_t remote_id   = UINT64_C(0xA5A5000000000001);
    const byte_t   tag         = 0x6CU;
    const uint64_t seqno       = 0U;

    cy_topic_t         topic;
    request_future_t*  fut = make_indexed_request_future(&fixture, &topic, message_tag, 20000, topic_hash);
    callback_capture_t cap = { 0 };
    cy_future_context_set(&fut->base, (cy_user_context_t){ { &cap } });
    cy_future_callback_set(&fut->base, request_callback);
    const size_t  callback_base = cap.count;
    const cy_us_t deadline_base = fut->base.timeout.deadline;

    fixture_fail_alloc_size(&fixture, sizeof(rxlog_block_t), 1U);
    dispatch_response_control(
      &fixture, (byte_t)header_rsp_rel, tag, seqno, topic_hash, message_tag, remote_id, fixture.now + 10U, false);
    TEST_ASSERT_EQUAL_size_t(0U, fixture.fail_size_count); // the injection was consumed, not absorbed elsewhere
    TEST_ASSERT_EQUAL_size_t(0U, fixture.unicast_send_count);
    TEST_ASSERT_EQUAL_size_t(callback_base, cap.count);
    TEST_ASSERT_EQUAL_UINT64(0U, fut->response_count);
    TEST_ASSERT_NULL(topic.request_log.blocks);
    TEST_ASSERT_TRUE(future_deadline_armed(&fut->base));
    TEST_ASSERT_EQUAL_INT64(deadline_base, fut->base.timeout.deadline);
    TEST_ASSERT_FALSE(cy_future_done(&fut->base));
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_future_error(&fut->base));
    TEST_ASSERT_EQUAL_size_t(1U, fixture.async_error_count);
    TEST_ASSERT_EQUAL_INT(CY_ERR_MEMORY, fixture.last_async_error);

    dispatch_response_control(
      &fixture, (byte_t)header_rsp_rel, tag, seqno, topic_hash, message_tag, remote_id, fixture.now + 20U, false);
    TEST_ASSERT_EQUAL_size_t(1U, fixture.unicast_send_count);
    TEST_ASSERT_EQUAL_UINT8(header_rsp_ack, fixture.last_unicast[0]);
    TEST_ASSERT_EQUAL_UINT8(tag, fixture.last_unicast[1]);
    TEST_ASSERT_EQUAL_UINT64(seqno, deserialize_u40(&fixture.last_unicast[2]));
    TEST_ASSERT_EQUAL_UINT64(topic_hash, deserialize_u64(&fixture.last_unicast[8]));
    TEST_ASSERT_EQUAL_UINT64(message_tag, deserialize_u64(&fixture.last_unicast[16]));
    TEST_ASSERT_EQUAL_size_t(callback_base + 1U, cap.count);
    TEST_ASSERT_TRUE(cy_future_done(&fut->base));
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_future_error(&fut->base));
    TEST_ASSERT_EQUAL_UINT64(1U, fut->response_count);

    cy_response_t moved = cy_response_move(&fut->base);
    TEST_ASSERT_EQUAL_UINT64(remote_id, moved.remote_id);
    TEST_ASSERT_EQUAL_UINT64(seqno, moved.seqno);
    TEST_ASSERT_NOT_NULL(moved.message.content);
    TEST_ASSERT_EQUAL_size_t(0U, cy_message_size(moved.message.content));
    cy_message_refcount_dec(moved.message.content);

    cy_future_destroy(&fut->base);
    TEST_ASSERT_NULL(topic.request_futures_by_tag);

    dispatch_response_control(
      &fixture, (byte_t)header_rsp_rel, tag, seqno, topic_hash, message_tag, remote_id, fixture.now + 30U, false);
    TEST_ASSERT_EQUAL_size_t(2U, fixture.unicast_send_count);
    TEST_ASSERT_EQUAL_UINT8(header_rsp_ack, fixture.last_unicast[0]);
    TEST_ASSERT_EQUAL_UINT8(tag, fixture.last_unicast[1]);
    TEST_ASSERT_EQUAL_UINT64(seqno, deserialize_u40(&fixture.last_unicast[2]));
    TEST_ASSERT_EQUAL_UINT64(topic_hash, deserialize_u64(&fixture.last_unicast[8]));
    TEST_ASSERT_EQUAL_UINT64(message_tag, deserialize_u64(&fixture.last_unicast[16]));

    dispatch_response_control(
      &fixture, (byte_t)header_rsp_rel, tag, seqno + 1U, topic_hash, message_tag, remote_id, fixture.now + 40U, false);
    TEST_ASSERT_EQUAL_size_t(3U, fixture.unicast_send_count);
    TEST_ASSERT_EQUAL_UINT8(header_rsp_nack, fixture.last_unicast[0]);
    TEST_ASSERT_EQUAL_UINT8(tag, fixture.last_unicast[1]);
    TEST_ASSERT_EQUAL_UINT64(seqno + 1U, deserialize_u40(&fixture.last_unicast[2]));
    TEST_ASSERT_EQUAL_UINT64(topic_hash, deserialize_u64(&fixture.last_unicast[8]));
    TEST_ASSERT_EQUAL_UINT64(message_tag, deserialize_u64(&fixture.last_unicast[16]));

    reap_responses(&fixture, &topic, fixture.now + (CY_CONFIG_TRANSIT_MAX_us) + (65536 * MEGA) + 1);
    TEST_ASSERT_TRUE(rxlog_is_empty(&topic.request_log));
    dispatch_response_control(
      &fixture, (byte_t)header_rsp_rel, tag, seqno, topic_hash, message_tag, remote_id, fixture.now + 60U, false);
    TEST_ASSERT_EQUAL_size_t(4U, fixture.unicast_send_count);
    TEST_ASSERT_EQUAL_UINT8(header_rsp_nack, fixture.last_unicast[0]); // log gone -> nack
    unindex_request_topic(&fixture, &topic);
    fixture_assert_clean(&fixture);
}

static void test_response_wire_reliable_client_gone_nacks(void)
{
    fixture_t fixture;
    fixture_init(&fixture);

    const uint64_t topic_hash  = UINT64_C(0x0102030405060708);
    const uint64_t message_tag = UINT64_C(0x8877665544332211);
    const uint64_t remote_id   = UINT64_C(0xA5A5000000000002);
    const byte_t   tag         = 0x7DU;
    const uint64_t seqno       = 0U;

    cy_topic_t        topic;
    request_future_t* fut = make_indexed_request_future(&fixture, &topic, message_tag, 20000, topic_hash);
    cy_future_destroy(&fut->base);
    TEST_ASSERT_NULL(topic.request_futures_by_tag);

    dispatch_response_control(
      &fixture, (byte_t)header_rsp_rel, tag, seqno, topic_hash, message_tag, remote_id, fixture.now + 10U, false);
    TEST_ASSERT_EQUAL_size_t(1U, fixture.unicast_send_count);
    TEST_ASSERT_EQUAL_UINT8(header_rsp_nack, fixture.last_unicast[0]);
    TEST_ASSERT_EQUAL_UINT8(tag, fixture.last_unicast[1]);
    TEST_ASSERT_EQUAL_UINT64(seqno, deserialize_u40(&fixture.last_unicast[2]));
    TEST_ASSERT_EQUAL_UINT64(topic_hash, deserialize_u64(&fixture.last_unicast[8]));
    TEST_ASSERT_EQUAL_UINT64(message_tag, deserialize_u64(&fixture.last_unicast[16]));

    unindex_request_topic(&fixture, &topic);
    fixture_assert_clean(&fixture);
}

static void test_request_future_dispose_destroys_publish_and_removes_index(void)
{
    fixture_t fixture;
    fixture_init(&fixture);
    g_dummy_publish_dispose_count = 0U;

    cy_topic_t        topic;
    request_future_t* fut = make_request_future(&fixture, &topic, UINT64_C(1005), 20000);
    fut->publish          = dummy_publish_new(&fixture.cy);
    future_deadline_arm(&fut->base, fixture.now + 1000U);

    cy_future_destroy(&fut->base);
    TEST_ASSERT_EQUAL_size_t(1U, g_dummy_publish_dispose_count);
    TEST_ASSERT_NULL(topic.request_futures_by_tag);
    fixture_assert_clean(&fixture);
}

static void test_request_publish_callback_pending_update_noop(void)
{
    fixture_t fixture;
    fixture_init(&fixture);
    g_dummy_publish_dispose_count = 0U;

    cy_topic_t        topic;
    request_future_t* fut = make_request_future(&fixture, &topic, UINT64_C(1006), 20000);
    fut->publish          = dummy_publish_new(&fixture.cy);
    cy_future_context_set(fut->publish, (cy_user_context_t){ { fut } });
    future_deadline_arm(&fut->base, fixture.now + 1000U);
    TEST_ASSERT_TRUE(future_deadline_armed(&fut->base));

    request_publish_callback(fut->publish); // pending status branch: no state change expected

    TEST_ASSERT_NOT_NULL(fut->publish);
    TEST_ASSERT_TRUE(future_deadline_armed(&fut->base));
    TEST_ASSERT_NOT_NULL(topic.request_futures_by_tag);
    TEST_ASSERT_EQUAL_size_t(0U, g_dummy_publish_dispose_count);

    cy_future_destroy(&fut->base);
    TEST_ASSERT_EQUAL_size_t(1U, g_dummy_publish_dispose_count);
    TEST_ASSERT_NULL(topic.request_futures_by_tag);
    fixture_assert_clean(&fixture);
}

static void test_send_response_ack_serialization(void)
{
    fixture_t fixture;
    fixture_init(&fixture);

    const cy_lane_t lane = make_lane(0xAABBCCDDEEFF0011ULL);

    send_response_ack(&fixture.cy,
                      NULL,
                      lane,
                      UINT64_C(0x0102030405060708),
                      UINT64_C(0x123456789A),
                      0x5AU,
                      UINT64_C(0x1122334455667788),
                      true);
    TEST_ASSERT_EQUAL_size_t(1U, fixture.unicast_send_count);
    TEST_ASSERT_EQUAL_size_t(HEADER_BYTES, fixture.last_unicast_size);
    TEST_ASSERT_EQUAL_UINT8(header_rsp_ack, fixture.last_unicast[0]);
    TEST_ASSERT_EQUAL_UINT8(0x5AU, fixture.last_unicast[1]);
    TEST_ASSERT_EQUAL_UINT64(UINT64_C(0x123456789A), deserialize_u40(&fixture.last_unicast[2]));
    TEST_ASSERT_EQUAL_UINT64(UINT64_C(0x1122334455667788), deserialize_u64(&fixture.last_unicast[8]));
    TEST_ASSERT_EQUAL_UINT64(UINT64_C(0x0102030405060708), deserialize_u64(&fixture.last_unicast[16]));

    send_response_ack(
      &fixture.cy, NULL, lane, UINT64_C(0xFFEEDDCCBBAA0099), UINT64_C(7), 0x17U, UINT64_C(0x8877665544332211), false);
    TEST_ASSERT_EQUAL_size_t(2U, fixture.unicast_send_count);
    TEST_ASSERT_EQUAL_size_t(HEADER_BYTES, fixture.last_unicast_size);
    TEST_ASSERT_EQUAL_UINT8(header_rsp_nack, fixture.last_unicast[0]);
    TEST_ASSERT_EQUAL_UINT8(0x17U, fixture.last_unicast[1]);
    TEST_ASSERT_EQUAL_UINT64(UINT64_C(7), deserialize_u40(&fixture.last_unicast[2]));
    TEST_ASSERT_EQUAL_UINT64(UINT64_C(0x8877665544332211), deserialize_u64(&fixture.last_unicast[8]));
    TEST_ASSERT_EQUAL_UINT64(UINT64_C(0xFFEEDDCCBBAA0099), deserialize_u64(&fixture.last_unicast[16]));

    fixture_assert_clean(&fixture);
}

void setUp(void)
{
    TEST_ASSERT_EQUAL_size_t(0U, cy_test_message_live_count());
    cy_test_message_reset_counters();
}

void tearDown(void) { TEST_ASSERT_EQUAL_size_t(0U, cy_test_message_live_count()); }

int main(void)
{
    UNITY_BEGIN();
    RUN_TEST(test_respond_argument_validation);
    RUN_TEST(test_respond_reliable_argument_validation);
    RUN_TEST(test_respond_reliable_initial_send_failure_returns_null);
    RUN_TEST(test_respond_reliable_ack_success);
    RUN_TEST(test_respond_reliable_nack_failure);
    RUN_TEST(test_respond_reliable_timeout_failure);
    RUN_TEST(test_respond_reliable_retransmit_then_ack);
    RUN_TEST(test_respond_reliable_cancel_ignores_late_ack);
    RUN_TEST(test_respond_reliable_mismatched_ack_ignored);
    RUN_TEST(test_respond_reliable_ack_match_field_mismatch_keeps_future_pending);
    RUN_TEST(test_respond_reliable_key_collision_increments_tag);
    RUN_TEST(test_respond_reliable_multicast_ack_rejected);
    RUN_TEST(test_message_refcount_primitives_destroy_once);
    RUN_TEST(test_on_response_best_effort_overwrite_and_callback);
    RUN_TEST(test_request_future_dispose_releases_last_response);
    RUN_TEST(test_on_response_deduplication);
    RUN_TEST(test_response_after_request_ack_seen_nack_unseen);
    RUN_TEST(test_first_responses_share_memory);
    RUN_TEST(test_long_stream_reaches_steady_state);
    RUN_TEST(test_response_expiration);
    RUN_TEST(test_on_response_reliable_oom_stays_pending_silent);
    RUN_TEST(test_response_wire_reliable_oom_silent_then_retransmit);
    RUN_TEST(test_response_wire_reliable_client_gone_nacks);
    RUN_TEST(test_request_future_dispose_destroys_publish_and_removes_index);
    RUN_TEST(test_request_publish_callback_pending_update_noop);
    RUN_TEST(test_send_response_ack_serialization);
    return UNITY_END();
}
