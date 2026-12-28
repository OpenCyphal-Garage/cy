#include <cy_platform.h>
#include <unity.h>
#include "api_mock_platform_utils.hpp"
#include "helpers.h"
#include "message.h"
#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <limits>
#include <vector>

namespace {
constexpr cy_us_t     ACK_TIMEOUT  = 100'000;
constexpr std::size_t header_bytes = 24U;

using header_t = std::array<unsigned char, header_bytes>;

struct test_platform_t final : api_test::test_platform_base_t
{
    cy_diag_t         diag{};
    cy_err_t          expected_async_error{ CY_OK }; // Any other error fails the test.
    std::size_t       async_error_count{ 0U };
    const cy_topic_t* last_async_error_topic{ nullptr };

    std::size_t fail_after{ std::numeric_limits<std::size_t>::max() };
    std::size_t new_alloc_count{ 0U };

    std::size_t                                  multicast_count{ 0U };
    std::size_t                                  reliable_multicast_count{ 0U };
    bool                                         fail_next_reliable_multicast{ false };
    std::uint32_t                                last_multicast_subject_id{ 0U };
    std::array<unsigned char, header_bytes + 1U> last_multicast{};
    cy_us_t                                      last_multicast_deadline{ 0 };
    cy_us_t                                      last_reliable_multicast_deadline{ 0 };

    std::size_t                             unicast_count{ 0U };
    std::array<unsigned char, header_bytes> last_unicast{};
    std::size_t                             unicast_extent{ 0U };
    bool                                    fail_next_unicast_send{ false };
    cy_us_t                                 last_unicast_deadline{ 0 };
    cy_us_t                                 last_reliable_unicast_deadline{ 0 };

    std::vector<header_t> message_headers; // All published messages, multicast and unicast, incl. retransmissions.
};

test_platform_t* platform_from(cy_platform_t* const platform)
{
    return api_test::platform_from<test_platform_t>(platform);
}

const test_platform_t* platform_from_const(const cy_platform_t* const platform)
{
    return api_test::platform_from_const<test_platform_t>(platform);
}

extern "C" cy_subject_writer_t* platform_subject_writer_new(cy_platform_t* const platform,
                                                            const std::uint32_t  subject_id)
{
    return api_test::subject_writer_new_tracked<test_platform_t>(platform, subject_id);
}

extern "C" void platform_subject_writer_destroy(cy_platform_t* const platform, cy_subject_writer_t* const writer)
{
    api_test::subject_writer_destroy_tracked<test_platform_t>(platform, writer);
}

extern "C" cy_err_t platform_subject_writer_send(cy_platform_t* const       platform,
                                                 cy_subject_writer_t* const writer,
                                                 const cy_us_t              deadline,
                                                 const cy_prio_t            priority,
                                                 const cy_bytes_t           message)
{
    (void)priority;
    test_platform_t* const self = platform_from(platform);
    self->multicast_count++;
    self->last_multicast_deadline   = deadline;
    self->last_multicast_subject_id = (writer != nullptr) ? writer->subject_id : 0U;
    self->last_multicast.fill(0U);

    std::size_t copied = 0U;
    for (const cy_bytes_t* frag = &message; (frag != nullptr) && (copied < self->last_multicast.size());
         frag                   = frag->next) {
        if ((frag->size == 0U) || (frag->data == nullptr)) {
            continue;
        }
        const std::size_t to_copy = std::min(self->last_multicast.size() - copied, frag->size);
        std::memcpy(self->last_multicast.data() + copied, frag->data, to_copy);
        copied += to_copy;
    }
    if (self->last_multicast[0] <= 1U) {
        (void)std::copy_n(self->last_multicast.begin(), header_bytes, self->message_headers.emplace_back().begin());
    }
    if ((self->last_multicast[0] & 63U) == 1U) {
        self->reliable_multicast_count++;
        self->last_reliable_multicast_deadline = deadline;
        if (self->fail_next_reliable_multicast) {
            self->fail_next_reliable_multicast = false;
            return CY_ERR_MEDIA;
        }
    }
    return CY_OK;
}

extern "C" cy_subject_reader_t* platform_subject_reader_new(cy_platform_t* const platform,
                                                            const std::uint32_t  subject_id,
                                                            const std::size_t    extent)
{
    return api_test::subject_reader_new_tracked<test_platform_t>(platform, subject_id, extent);
}

extern "C" void platform_subject_reader_extent_set(cy_platform_t* const       platform,
                                                   cy_subject_reader_t* const reader,
                                                   const std::size_t          extent)
{
    api_test::subject_reader_extent_set_tracked<test_platform_t>(platform, reader, extent);
}

extern "C" void platform_subject_reader_destroy(cy_platform_t* const platform, cy_subject_reader_t* const reader)
{
    api_test::subject_reader_destroy_tracked<test_platform_t>(platform, reader);
}

extern "C" cy_err_t platform_unicast_send(cy_platform_t* const   platform,
                                          const cy_lane_t* const lane,
                                          const cy_us_t          deadline,
                                          const cy_bytes_t       message)
{
    (void)lane;

    test_platform_t* const self = platform_from(platform);
    self->unicast_count++;
    self->last_unicast_deadline = deadline;
    self->last_unicast.fill(0U);

    std::size_t copied = 0U;
    for (const cy_bytes_t* frag = &message; (frag != nullptr) && (copied < self->last_unicast.size());
         frag                   = frag->next) {
        if ((frag->size == 0U) || (frag->data == nullptr)) {
            continue;
        }
        const std::size_t to_copy = std::min(self->last_unicast.size() - copied, frag->size);
        std::memcpy(self->last_unicast.data() + copied, frag->data, to_copy);
        copied += to_copy;
    }
    if (self->last_unicast[0] <= 1U) {
        self->message_headers.push_back(self->last_unicast);
    }
    if ((self->last_unicast[0] & 63U) == 1U) {
        self->last_reliable_unicast_deadline = deadline;
    }
    if (self->fail_next_unicast_send) {
        self->fail_next_unicast_send = false;
        return CY_ERR_MEDIA;
    }
    return CY_OK;
}

extern "C" void platform_unicast_extent_set(cy_platform_t* const platform, const std::size_t extent)
{
    platform_from(platform)->unicast_extent = extent;
}

extern "C" cy_err_t platform_spin(cy_platform_t* const platform, const cy_us_t deadline)
{
    (void)platform;
    (void)deadline;
    return CY_OK;
}

extern "C" cy_us_t platform_now(cy_platform_t* const platform) { return platform_from_const(platform)->now; }

extern "C" void* platform_realloc(cy_platform_t* const platform, void* const ptr, const std::size_t size)
{
    test_platform_t* const self = platform_from(platform);
    if ((ptr == nullptr) && (size > 0U)) {
        if (self->new_alloc_count >= self->fail_after) {
            return nullptr;
        }
        self->new_alloc_count++;
    }
    return api_test::core_heap_realloc<test_platform_t>(platform, ptr, size);
}

extern "C" std::uint64_t platform_random(cy_platform_t* const platform)
{
    return api_test::random_lcg<test_platform_t>(platform);
}

extern "C" void platform_diag_async_error(cy_diag_t* const    diag,
                                          cy_topic_t* const   topic,
                                          const cy_err_t      error,
                                          const std::uint16_t line_number)
{
    (void)line_number;
    auto* const self = static_cast<test_platform_t*>(diag->user_context.ptr[0]);
    TEST_ASSERT_NOT_EQUAL_INT(CY_OK, error);
    TEST_ASSERT_EQUAL_INT(self->expected_async_error, error);
    self->async_error_count++;
    self->last_async_error_topic = topic;
}

const cy_diag_vtable_t platform_diag_vtable = {
    .async_error       = platform_diag_async_error,
    .topic_created     = nullptr,
    .topic_destroyed   = nullptr,
    .topic_reallocated = nullptr,
    .gossip_processed  = nullptr,
};

struct callback_capture_t
{
    bool     called{ false };
    bool     done{ false };
    cy_err_t error{ CY_OK };
};

extern "C" void on_done_capture(cy_future_t* const fut)
{
    const cy_user_context_t ctx = cy_future_context(fut);
    auto* const             cap = static_cast<callback_capture_t*>(ctx.ptr[0]);
    TEST_ASSERT_NOT_NULL(cap);
    cap->called = true;
    cap->done   = cy_future_done(fut);
    cap->error  = cy_future_error(fut);
}

void callback_capture_reset(callback_capture_t& capture)
{
    capture.called = false;
    capture.done   = false;
    capture.error  = CY_OK;
}

void callback_capture_bind(cy_future_t* const fut, callback_capture_t& capture)
{
    callback_capture_reset(capture);
    cy_user_context_t ctx = CY_USER_CONTEXT_EMPTY;
    ctx.ptr[0]            = &capture;
    cy_future_context_set(fut, ctx);
}

void assert_future_state(const cy_future_t* const future, const bool done, const cy_err_t error)
{
    TEST_ASSERT_EQUAL_INT(done ? 1 : 0, cy_future_done(future) ? 1 : 0);
    TEST_ASSERT_EQUAL_INT(error, cy_future_error(future));
}

void assert_publish_state(const cy_future_t* const future, const bool done, const cy_err_t error)
{
    assert_future_state(future, done, error);
}

cy_message_t* make_ack_message_with_incompatibility(test_platform_t* const self,
                                                    const std::uint64_t    tag,
                                                    const std::uint64_t    topic_hash,
                                                    const std::uint32_t    incompatibility)
{
    // ACK wire header layout:
    // [0] type, [4..7] incompatibility, [8..15] topic hash, [16..23] tag.
    std::array<unsigned char, header_bytes> wire{};
    wire[0] = 2U;
    for (std::size_t i = 0U; i < 4U; i++) {
        wire.at(4U + i) = static_cast<unsigned char>((incompatibility >> (i * 8U)) & 0xFFU);
    }
    for (std::size_t i = 0U; i < 8U; i++) {
        wire.at(8U + i) = static_cast<unsigned char>((topic_hash >> (i * 8U)) & 0xFFU);
    }
    for (std::size_t i = 0U; i < 8U; i++) {
        wire.at(16U + i) = static_cast<unsigned char>((tag >> (i * 8U)) & 0xFFU);
    }
    return cy_test_message_make(&self->message_heap, wire.data(), wire.size());
}

cy_message_t* make_ack_message(test_platform_t* const self, const std::uint64_t tag, const std::uint64_t topic_hash)
{
    return make_ack_message_with_incompatibility(self, tag, topic_hash, 0U);
}

void dispatch_ack(test_platform_t* const self,
                  const std::uint64_t    tag,
                  const std::uint64_t    topic_hash,
                  const std::uint64_t    remote_id,
                  const cy_us_t          timestamp)
{
    cy_message_t* const msg = make_ack_message(self, tag, topic_hash);
    TEST_ASSERT_NOT_NULL(msg);

    cy_message_ts_t message{};
    message.timestamp = timestamp;
    message.content   = msg;

    const cy_lane_t lane = { .id = remote_id, .ctx = { { 0 } }, .prio = cy_prio_nominal };
    cy_on_message(&self->platform, lane, nullptr, message);
}

void dispatch_ack_with_incompatibility(test_platform_t* const self,
                                       const std::uint64_t    tag,
                                       const std::uint64_t    topic_hash,
                                       const std::uint64_t    remote_id,
                                       const cy_us_t          timestamp,
                                       const std::uint32_t    incompatibility)
{
    cy_message_t* const msg = make_ack_message_with_incompatibility(self, tag, topic_hash, incompatibility);
    TEST_ASSERT_NOT_NULL(msg);

    cy_message_ts_t message{};
    message.timestamp = timestamp;
    message.content   = msg;

    const cy_lane_t lane = { .id = remote_id, .ctx = { { 0 } }, .prio = cy_prio_nominal };
    cy_on_message(&self->platform, lane, nullptr, message);
}

void platform_set_fail_after(test_platform_t* const self, const std::size_t fail_after)
{
    self->fail_after      = fail_after;
    self->new_alloc_count = 0U;
}

std::uint64_t captured_tag(const test_platform_t& self)
{
    std::uint64_t tag = 0U;
    for (std::size_t i = 0U; i < 8U; i++) {
        tag |= static_cast<std::uint64_t>(self.last_multicast.at(16U + i)) << (i * 8U);
    }
    return tag;
}

void spin_to(test_platform_t& p, const cy_us_t new_now)
{
    p.now = new_now;
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_once(p.cy));
}

cy_publisher_t* setup_publisher(const test_platform_t& p, const char* const topic_name)
{
    cy_publisher_t* const pub = cy_advertise(p.cy, cy_str(topic_name));
    TEST_ASSERT_NOT_NULL(pub);
    cy_ack_timeout_set(pub, ACK_TIMEOUT, 0);
    return pub;
}

std::uint64_t topic_hash_for(const test_platform_t& p, const char* const topic_name)
{
    const cy_topic_t* const topic = cy_topic_find_by_name(p.cy, cy_str(topic_name));
    TEST_ASSERT_NOT_NULL(topic);
    return cy_topic_hash(topic);
}

void build_association(test_platform_t&    p,
                       cy_publisher_t*     pub,
                       const char* const   topic_name,
                       const std::uint64_t remote_id)
{
    const std::uint64_t hash = topic_hash_for(p, topic_name);
    const cy_bytes_t    msg  = { .size = 1U, .data = "\xBB", .next = nullptr };
    cy_future_t* const  fut  = cy_publish_reliable(pub, p.now + 5'000'000LL, msg);
    TEST_ASSERT_NOT_NULL(fut);
    const std::uint64_t tag = captured_tag(p);
    dispatch_ack(&p, tag, hash, remote_id, p.now);
    cy_future_destroy(fut);
}

void platform_init(test_platform_t* self);
void platform_deinit(test_platform_t* self);

void test_begin(test_platform_t& p)
{
    platform_init(&p);
    cy_test_message_reset_counters();
}

void test_end(test_platform_t& p) { platform_deinit(&p); }

void platform_init(test_platform_t* const self)
{
    *self              = test_platform_t{};
    self->random_state = 1U;

    guarded_heap_init(&self->core_heap, UINT64_C(0xFACEB00C12345678));
    guarded_heap_init(&self->message_heap, UINT64_C(0xDEC0DE1234567890));

    self->vtable.subject_writer_new     = platform_subject_writer_new;
    self->vtable.subject_writer_destroy = platform_subject_writer_destroy;
    self->vtable.subject_writer_send    = platform_subject_writer_send;

    self->vtable.subject_reader_new        = platform_subject_reader_new;
    self->vtable.subject_reader_extent_set = platform_subject_reader_extent_set;
    self->vtable.subject_reader_destroy    = platform_subject_reader_destroy;

    self->vtable.unicast            = platform_unicast_send;
    self->vtable.unicast_extent_set = platform_unicast_extent_set;

    self->vtable.spin    = platform_spin;
    self->vtable.now     = platform_now;
    self->vtable.realloc = platform_realloc;
    self->vtable.random  = platform_random;

    api_test::init_platform_base(self->platform, self->vtable);

    self->cy = cy_new(&self->platform, cy_str("test"), cy_str_t{ 0, nullptr });
    TEST_ASSERT_NOT_NULL(self->cy);
    self->diag = cy_diag_t{ .next = nullptr, .user_context = CY_USER_CONTEXT_EMPTY, .vtable = &platform_diag_vtable };
    self->diag.user_context.ptr[0] = self;
    cy_diag_add(self->cy, &self->diag);
}

void platform_deinit(test_platform_t* const self) { api_test::standard_deinit(*self); }

void test_null_publisher()
{
    test_platform_t platform{};
    test_begin(platform);

    const cy_bytes_t empty_message = { .size = 0U, .data = nullptr, .next = nullptr };
    TEST_ASSERT_NULL(cy_publish_reliable(nullptr, 1'000'000, empty_message));

    test_end(platform);
}

void test_negative_deadline()
{
    test_platform_t platform{};
    test_begin(platform);

    cy_publisher_t* const pub = setup_publisher(platform, "reliable/negative_deadline");

    const cy_bytes_t empty_message = { .size = 0U, .data = nullptr, .next = nullptr };
    TEST_ASSERT_NULL(cy_publish_reliable(pub, -1, empty_message));

    cy_unadvertise(pub);
    test_end(platform);
}

void test_null_data_nonzero_size()
{
    test_platform_t platform{};
    test_begin(platform);

    cy_publisher_t* const pub = setup_publisher(platform, "reliable/null_data_nonzero");

    const cy_bytes_t bad_message = { .size = 1U, .data = nullptr, .next = nullptr };
    TEST_ASSERT_NULL(cy_publish_reliable(pub, 1'000'000, bad_message));

    cy_unadvertise(pub);
    test_end(platform);
}

void test_no_subscribers_single_ack_succeeds()
{
    test_platform_t platform{};
    test_begin(platform);

    static const char* const topic_name = "reliable/no_subscribers_single_ack";
    cy_publisher_t* const    pub        = setup_publisher(platform, topic_name);

    const cy_bytes_t    msg  = { .size = 1U, .data = "\xA1", .next = nullptr };
    cy_future_t* const  fut  = cy_publish_reliable(pub, platform.now + 1'000'000, msg);
    const std::uint64_t tag  = captured_tag(platform);
    const std::uint64_t hash = topic_hash_for(platform, topic_name);
    TEST_ASSERT_NOT_NULL(fut);

    dispatch_ack(&platform, tag, hash, UINT64_C(0xABCDEF01), platform.now);
    assert_publish_state(fut, true, CY_OK);

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    test_end(platform);
}

void test_no_subscribers_timeout_fails()
{
    test_platform_t platform{};
    test_begin(platform);

    cy_publisher_t* const pub = setup_publisher(platform, "reliable/no_subscribers_timeout");

    const cy_bytes_t   msg      = { .size = 1U, .data = "\xA2", .next = nullptr };
    const cy_us_t      deadline = platform.now + ACK_TIMEOUT;
    cy_future_t* const fut      = cy_publish_reliable(pub, deadline, msg);
    TEST_ASSERT_NOT_NULL(fut);

    spin_to(platform, deadline + 1);
    assert_publish_state(fut, true, CY_ERR_DELIVERY);

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    test_end(platform);
}

void test_no_subscribers_timeout_with_prior_ack_succeeds()
{
    test_platform_t platform{};
    test_begin(platform);

    static const char* const topic_name = "reliable/no_subscribers_timeout_ack";
    cy_publisher_t* const    pub        = setup_publisher(platform, topic_name);

    const cy_bytes_t    msg  = { .size = 1U, .data = "\xA3", .next = nullptr };
    cy_future_t* const  fut  = cy_publish_reliable(pub, platform.now + 1'000'000, msg);
    const std::uint64_t tag  = captured_tag(platform);
    const std::uint64_t hash = topic_hash_for(platform, topic_name);
    TEST_ASSERT_NOT_NULL(fut);

    dispatch_ack(&platform, tag, hash, UINT64_C(0x01020304), platform.now);
    assert_publish_state(fut, true, CY_OK);

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    test_end(platform);
}

void test_one_subscriber_acked()
{
    test_platform_t platform{};
    test_begin(platform);

    static const char* const topic_name = "reliable/one_subscriber_acked";
    cy_publisher_t* const    pub        = setup_publisher(platform, topic_name);
    build_association(platform, pub, topic_name, UINT64_C(0x1111));

    const cy_bytes_t    msg  = { .size = 1U, .data = "\xA4", .next = nullptr };
    cy_future_t* const  fut  = cy_publish_reliable(pub, platform.now + 1'000'000, msg);
    const std::uint64_t tag  = captured_tag(platform);
    const std::uint64_t hash = topic_hash_for(platform, topic_name);
    TEST_ASSERT_NOT_NULL(fut);

    dispatch_ack(&platform, tag, hash, UINT64_C(0x1111), platform.now);
    assert_publish_state(fut, true, CY_OK);

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    test_end(platform);
}

void test_two_subscribers_both_acked()
{
    test_platform_t platform{};
    test_begin(platform);

    static const char* const topic_name = "reliable/two_subscribers_both_acked";
    cy_publisher_t* const    pub        = setup_publisher(platform, topic_name);
    build_association(platform, pub, topic_name, UINT64_C(0x2222));
    build_association(platform, pub, topic_name, UINT64_C(0x3333));

    const cy_bytes_t    msg  = { .size = 1U, .data = "\xA5", .next = nullptr };
    cy_future_t* const  fut  = cy_publish_reliable(pub, platform.now + 1'000'000, msg);
    const std::uint64_t tag  = captured_tag(platform);
    const std::uint64_t hash = topic_hash_for(platform, topic_name);
    TEST_ASSERT_NOT_NULL(fut);

    dispatch_ack(&platform, tag, hash, UINT64_C(0x2222), platform.now);
    assert_future_state(fut, false, CY_OK);
    dispatch_ack(&platform, tag, hash, UINT64_C(0x3333), platform.now);
    assert_publish_state(fut, true, CY_OK);

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    test_end(platform);
}

void test_two_subscribers_one_acks()
{
    test_platform_t platform{};
    test_begin(platform);

    static const char* const topic_name = "reliable/two_subscribers_one_acks";
    cy_publisher_t* const    pub        = setup_publisher(platform, topic_name);
    build_association(platform, pub, topic_name, UINT64_C(0x4444));
    build_association(platform, pub, topic_name, UINT64_C(0x5555));

    const cy_bytes_t    msg      = { .size = 1U, .data = "\xA6", .next = nullptr };
    const cy_us_t       deadline = platform.now + ACK_TIMEOUT;
    cy_future_t* const  fut      = cy_publish_reliable(pub, deadline, msg);
    const std::uint64_t tag      = captured_tag(platform);
    const std::uint64_t hash     = topic_hash_for(platform, topic_name);
    TEST_ASSERT_NOT_NULL(fut);

    dispatch_ack(&platform, tag, hash, UINT64_C(0x4444), platform.now);
    assert_future_state(fut, false, CY_OK);

    spin_to(platform, deadline + 1);
    assert_publish_state(fut, true, CY_OK);

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    test_end(platform);
}

void test_two_subscribers_none_ack_timeout()
{
    test_platform_t platform{};
    test_begin(platform);

    static const char* const topic_name = "reliable/two_subscribers_none_ack_timeout";
    cy_publisher_t* const    pub        = setup_publisher(platform, topic_name);
    build_association(platform, pub, topic_name, UINT64_C(0x6666));
    build_association(platform, pub, topic_name, UINT64_C(0x7777));

    const cy_bytes_t   msg      = { .size = 1U, .data = "\xA7", .next = nullptr };
    const cy_us_t      deadline = platform.now + ACK_TIMEOUT;
    cy_future_t* const fut      = cy_publish_reliable(pub, deadline, msg);
    TEST_ASSERT_NOT_NULL(fut);

    spin_to(platform, deadline + 1);
    assert_publish_state(fut, true, CY_ERR_DELIVERY);

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    test_end(platform);
}

void test_retransmission_on_timeout()
{
    test_platform_t platform{};
    test_begin(platform);

    static const char* const topic_name = "reliable/retransmission_on_timeout";
    cy_publisher_t* const    pub        = setup_publisher(platform, topic_name);

    const cy_bytes_t    msg      = { .size = 1U, .data = "\xA8", .next = nullptr };
    const cy_us_t       deadline = platform.now + (5 * ACK_TIMEOUT);
    cy_future_t* const  fut      = cy_publish_reliable(pub, deadline, msg);
    const std::uint64_t tag      = captured_tag(platform);
    const std::uint64_t hash     = topic_hash_for(platform, topic_name);
    TEST_ASSERT_NOT_NULL(fut);

    const std::size_t initial_rel_multicast_count = platform.reliable_multicast_count;
    const cy_us_t     t0                          = platform.now;
    spin_to(platform, t0 + ACK_TIMEOUT + 1);
    TEST_ASSERT_TRUE(platform.reliable_multicast_count > initial_rel_multicast_count);

    dispatch_ack(&platform, tag, hash, UINT64_C(0x8888), platform.now);
    assert_publish_state(fut, true, CY_OK);

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    test_end(platform);
}

void test_initial_send_failure_returns_null()
{
    test_platform_t platform{};
    test_begin(platform);

    cy_publisher_t* const pub = setup_publisher(platform, "reliable/initial_send_failure_returns_null");

    const cy_bytes_t msg                  = { .size = 1U, .data = "\xC0", .next = nullptr };
    platform.fail_next_reliable_multicast = true;
    TEST_ASSERT_NULL(cy_publish_reliable(pub, platform.now + (5 * ACK_TIMEOUT), msg));
    TEST_ASSERT_FALSE(platform.fail_next_reliable_multicast);

    cy_unadvertise(pub);
    test_end(platform);
}

void test_single_remaining_retry_switches_to_unicast()
{
    test_platform_t platform{};
    test_begin(platform);

    static const char* const topic_name = "reliable/single_remaining_not_last_attempt_stays_multicast";
    cy_publisher_t* const    pub        = setup_publisher(platform, topic_name);
    build_association(platform, pub, topic_name, UINT64_C(0xA123));

    const cy_bytes_t    msg      = { .size = 1U, .data = "\xC1", .next = nullptr };
    const cy_us_t       deadline = platform.now + (10 * ACK_TIMEOUT);
    cy_future_t* const  fut      = cy_publish_reliable(pub, deadline, msg);
    const std::uint64_t tag      = captured_tag(platform);
    const std::uint64_t hash     = topic_hash_for(platform, topic_name);
    TEST_ASSERT_NOT_NULL(fut);

    const std::size_t unicast_before   = platform.unicast_count;
    const std::size_t multicast_before = platform.reliable_multicast_count;
    const cy_us_t     t0               = platform.now;
    spin_to(platform, t0 + ACK_TIMEOUT + 1);
    TEST_ASSERT_TRUE(platform.unicast_count > unicast_before);
    TEST_ASSERT_EQUAL_size_t(multicast_before, platform.reliable_multicast_count);

    dispatch_ack(&platform, tag, hash, UINT64_C(0xA123), platform.now);
    assert_publish_state(fut, true, CY_OK);

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    test_end(platform);
}

void test_retransmission_send_error_does_not_abort_future()
{
    test_platform_t platform{};
    test_begin(platform);

    cy_publisher_t* const pub = setup_publisher(platform, "reliable/retransmission_send_error");

    const cy_bytes_t   msg      = { .size = 1U, .data = "\xC2", .next = nullptr };
    const cy_us_t      deadline = platform.now + (5 * ACK_TIMEOUT);
    cy_future_t* const fut      = cy_publish_reliable(pub, deadline, msg);
    TEST_ASSERT_NOT_NULL(fut);

    cy_diag_remove(platform.cy, &platform.diag);
    const std::size_t multicast_before    = platform.reliable_multicast_count;
    platform.fail_next_reliable_multicast = true;
    const cy_us_t t0                      = platform.now;
    spin_to(platform, t0 + ACK_TIMEOUT + 1);

    TEST_ASSERT_TRUE(platform.reliable_multicast_count > multicast_before);
    TEST_ASSERT_FALSE(platform.fail_next_reliable_multicast);
    assert_future_state(fut, false, CY_ERR_MEDIA);

    spin_to(platform, deadline + 1);
    assert_publish_state(fut, true, CY_ERR_DELIVERY);

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    test_end(platform);
}

void test_retransmission_send_error_partial_known_acks_fails()
{
    test_platform_t platform{};
    test_begin(platform);

    static const char* const topic_name = "reliable/retransmission_send_error_partial_known_acks_fails";
    cy_publisher_t* const    pub        = setup_publisher(platform, topic_name);
    build_association(platform, pub, topic_name, UINT64_C(0xCA01));
    build_association(platform, pub, topic_name, UINT64_C(0xCA02));

    const cy_bytes_t    msg      = { .size = 1U, .data = "\xC5", .next = nullptr };
    const cy_us_t       deadline = platform.now + (5 * ACK_TIMEOUT);
    cy_future_t* const  fut      = cy_publish_reliable(pub, deadline, msg);
    const std::uint64_t tag      = captured_tag(platform);
    const std::uint64_t hash     = topic_hash_for(platform, topic_name);
    TEST_ASSERT_NOT_NULL(fut);

    cy_diag_remove(platform.cy, &platform.diag);
    platform.fail_next_reliable_multicast = true;
    const cy_us_t t0                      = platform.now;
    spin_to(platform, t0 + ACK_TIMEOUT + 1);

    dispatch_ack(&platform, tag, hash, UINT64_C(0xCA01), platform.now);
    assert_future_state(fut, false, CY_ERR_MEDIA);

    spin_to(platform, deadline + 1);
    assert_publish_state(fut, true, CY_OK);

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    test_end(platform);
}

void test_retransmission_send_error_all_known_acks_succeeds()
{
    test_platform_t platform{};
    test_begin(platform);

    static const char* const topic_name = "reliable/retransmission_send_error_all_known_acks_succeeds";
    cy_publisher_t* const    pub        = setup_publisher(platform, topic_name);
    build_association(platform, pub, topic_name, UINT64_C(0xCB01));
    build_association(platform, pub, topic_name, UINT64_C(0xCB02));

    const cy_bytes_t    msg  = { .size = 1U, .data = "\xC6", .next = nullptr };
    cy_future_t* const  fut  = cy_publish_reliable(pub, platform.now + (5 * ACK_TIMEOUT), msg);
    const std::uint64_t tag  = captured_tag(platform);
    const std::uint64_t hash = topic_hash_for(platform, topic_name);
    TEST_ASSERT_NOT_NULL(fut);

    cy_diag_remove(platform.cy, &platform.diag);
    platform.fail_next_reliable_multicast = true;
    const cy_us_t t0                      = platform.now;
    spin_to(platform, t0 + ACK_TIMEOUT + 1);

    dispatch_ack(&platform, tag, hash, UINT64_C(0xCB01), platform.now);
    assert_future_state(fut, false, CY_ERR_MEDIA);
    dispatch_ack(&platform, tag, hash, UINT64_C(0xCB02), platform.now);
    assert_publish_state(fut, true, CY_OK);

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    test_end(platform);
}

void test_retransmission_send_error_no_associations_single_ack_succeeds()
{
    test_platform_t platform{};
    test_begin(platform);

    static const char* const topic_name = "reliable/retransmission_send_error_no_associations_single_ack_succeeds";
    cy_publisher_t* const    pub        = setup_publisher(platform, topic_name);

    const cy_bytes_t    msg  = { .size = 1U, .data = "\xC7", .next = nullptr };
    cy_future_t* const  fut  = cy_publish_reliable(pub, platform.now + (5 * ACK_TIMEOUT), msg);
    const std::uint64_t tag  = captured_tag(platform);
    const std::uint64_t hash = topic_hash_for(platform, topic_name);
    TEST_ASSERT_NOT_NULL(fut);

    cy_diag_remove(platform.cy, &platform.diag);
    platform.fail_next_reliable_multicast = true;
    const cy_us_t t0                      = platform.now;
    spin_to(platform, t0 + ACK_TIMEOUT + 1);

    dispatch_ack(&platform, tag, hash, UINT64_C(0xCC01), platform.now);
    assert_publish_state(fut, true, CY_OK);

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    test_end(platform);
}

void test_retransmission_send_error_is_sticky_across_retries()
{
    test_platform_t platform{};
    test_begin(platform);

    cy_publisher_t* const pub = setup_publisher(platform, "reliable/retransmission_send_error_sticky");

    const cy_bytes_t   msg      = { .size = 1U, .data = "\xC8", .next = nullptr };
    const cy_us_t      deadline = platform.now + (10 * ACK_TIMEOUT);
    cy_future_t* const fut      = cy_publish_reliable(pub, deadline, msg);
    TEST_ASSERT_NOT_NULL(fut);

    cy_diag_remove(platform.cy, &platform.diag);
    platform.fail_next_reliable_multicast = true;
    const cy_us_t t0                      = platform.now;

    spin_to(platform, t0 + ACK_TIMEOUT + 1);
    assert_future_state(fut, false, CY_ERR_MEDIA);
    const std::size_t sends_after_first_retry = platform.reliable_multicast_count;

    spin_to(platform, t0 + ACK_TIMEOUT + 1 + (2 * ACK_TIMEOUT) + 1);
    TEST_ASSERT_TRUE(platform.reliable_multicast_count > sends_after_first_retry);
    assert_future_state(fut, false, CY_ERR_MEDIA);

    spin_to(platform, deadline + 1);
    assert_publish_state(fut, true, CY_ERR_DELIVERY);

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    test_end(platform);
}

void test_exponential_backoff_second_timeout()
{
    test_platform_t platform{};
    test_begin(platform);

    static const char* const topic_name = "reliable/exponential_backoff_second_timeout";
    cy_publisher_t* const    pub        = setup_publisher(platform, topic_name);

    const cy_bytes_t    msg      = { .size = 1U, .data = "\xA9", .next = nullptr };
    const cy_us_t       deadline = platform.now + (100 * ACK_TIMEOUT);
    cy_future_t* const  fut      = cy_publish_reliable(pub, deadline, msg);
    const std::uint64_t tag      = captured_tag(platform);
    const std::uint64_t hash     = topic_hash_for(platform, topic_name);
    TEST_ASSERT_NOT_NULL(fut);

    const cy_us_t t0 = platform.now;
    spin_to(platform, t0 + ACK_TIMEOUT + 1);
    const std::size_t count_1 = platform.reliable_multicast_count;
    spin_to(platform, t0 + ACK_TIMEOUT + 1 + (2 * ACK_TIMEOUT) + 1);
    const std::size_t count_2 = platform.reliable_multicast_count;
    TEST_ASSERT_TRUE(count_2 > count_1);

    dispatch_ack(&platform, tag, hash, UINT64_C(0x9999), platform.now);
    assert_publish_state(fut, true, CY_OK);

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    test_end(platform);
}

void test_last_attempt_no_further_retransmission()
{
    test_platform_t platform{};
    test_begin(platform);

    static const char* const topic_name = "reliable/last_attempt_no_further_retransmission";
    cy_publisher_t* const    pub        = setup_publisher(platform, topic_name);

    const cy_bytes_t    msg      = { .size = 1U, .data = "\xAA", .next = nullptr };
    const cy_us_t       deadline = platform.now + (5 * ACK_TIMEOUT);
    cy_future_t* const  fut      = cy_publish_reliable(pub, deadline, msg);
    const std::uint64_t tag      = captured_tag(platform);
    const std::uint64_t hash     = topic_hash_for(platform, topic_name);
    TEST_ASSERT_NOT_NULL(fut);

    const cy_us_t t0 = platform.now;
    spin_to(platform, t0 + ACK_TIMEOUT + 1);
    const std::size_t count_after_last_attempt = platform.reliable_multicast_count;

    spin_to(platform, t0 + (4 * ACK_TIMEOUT));
    TEST_ASSERT_EQUAL_size_t(count_after_last_attempt, platform.reliable_multicast_count);

    dispatch_ack(&platform, tag, hash, UINT64_C(0xAAAA), platform.now);
    assert_publish_state(fut, true, CY_OK);

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    test_end(platform);
}

void test_unicast_retry_single_remaining()
{
    test_platform_t platform{};
    test_begin(platform);

    static const char* const topic_name = "reliable/unicast_retry_single_remaining";
    cy_publisher_t* const    pub        = setup_publisher(platform, topic_name);
    build_association(platform, pub, topic_name, UINT64_C(0x1234));
    build_association(platform, pub, topic_name, UINT64_C(0x5678));

    const cy_bytes_t    msg      = { .size = 1U, .data = "\xAB", .next = nullptr };
    const cy_us_t       deadline = platform.now + (5 * ACK_TIMEOUT);
    cy_future_t* const  fut      = cy_publish_reliable(pub, deadline, msg);
    const std::uint64_t tag      = captured_tag(platform);
    const std::uint64_t hash     = topic_hash_for(platform, topic_name);
    TEST_ASSERT_NOT_NULL(fut);

    dispatch_ack(&platform, tag, hash, UINT64_C(0x1234), platform.now);
    assert_future_state(fut, false, CY_OK);

    const std::size_t unicast_before = platform.unicast_count;
    const cy_us_t     t0             = platform.now;
    spin_to(platform, t0 + ACK_TIMEOUT + 1);
    TEST_ASSERT_TRUE(platform.unicast_count > unicast_before);

    dispatch_ack(&platform, tag, hash, UINT64_C(0x5678), platform.now);
    assert_publish_state(fut, true, CY_OK);

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    test_end(platform);
}

void test_tight_deadline_no_retransmission()
{
    test_platform_t platform{};
    test_begin(platform);

    cy_publisher_t* const pub = setup_publisher(platform, "reliable/tight_deadline_no_retransmission");

    const cy_bytes_t   msg      = { .size = 1U, .data = "\xAC", .next = nullptr };
    const cy_us_t      deadline = platform.now + ACK_TIMEOUT;
    cy_future_t* const fut      = cy_publish_reliable(pub, deadline, msg);
    TEST_ASSERT_NOT_NULL(fut);
    TEST_ASSERT_EQUAL_UINT8(1U, static_cast<std::uint8_t>(platform.last_multicast[0] & 63U));

    const std::size_t count_before_spin = platform.reliable_multicast_count;
    spin_to(platform, deadline + 1);
    assert_publish_state(fut, true, CY_ERR_DELIVERY);
    TEST_ASSERT_EQUAL_size_t(count_before_spin, platform.reliable_multicast_count);

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    test_end(platform);
}

void test_tight_deadline_ack_succeeds()
{
    test_platform_t platform{};
    test_begin(platform);

    static const char* const topic_name = "reliable/tight_deadline_ack_succeeds";
    cy_publisher_t* const    pub        = setup_publisher(platform, topic_name);

    const cy_bytes_t    msg      = { .size = 1U, .data = "\xAD", .next = nullptr };
    const cy_us_t       deadline = platform.now + ACK_TIMEOUT;
    cy_future_t* const  fut      = cy_publish_reliable(pub, deadline, msg);
    const std::uint64_t tag      = captured_tag(platform);
    const std::uint64_t hash     = topic_hash_for(platform, topic_name);
    TEST_ASSERT_NOT_NULL(fut);

    dispatch_ack(&platform, tag, hash, UINT64_C(0xABCD), platform.now);
    assert_publish_state(fut, true, CY_OK);

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    test_end(platform);
}

void test_scheduler_lag_at_deadline_no_retransmission()
{
    test_platform_t platform{};
    test_begin(platform);

    cy_publisher_t* const pub = setup_publisher(platform, "reliable/scheduler_lag_at_deadline_no_retransmission");

    const cy_bytes_t   msg      = { .size = 1U, .data = "\xD1", .next = nullptr };
    const cy_us_t      deadline = platform.now + (5 * ACK_TIMEOUT);
    cy_future_t* const fut      = cy_publish_reliable(pub, deadline, msg);
    TEST_ASSERT_NOT_NULL(fut);

    const std::size_t sends_before_spin = platform.reliable_multicast_count;
    spin_to(platform, deadline);
    assert_publish_state(fut, true, CY_ERR_DELIVERY);
    TEST_ASSERT_EQUAL_size_t(sends_before_spin, platform.reliable_multicast_count);

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    test_end(platform);
}

void test_scheduler_lag_past_deadline_no_retransmission()
{
    test_platform_t platform{};
    test_begin(platform);

    cy_publisher_t* const pub = setup_publisher(platform, "reliable/scheduler_lag_past_deadline_no_retransmission");

    const cy_bytes_t   msg      = { .size = 1U, .data = "\xD2", .next = nullptr };
    const cy_us_t      deadline = platform.now + (5 * ACK_TIMEOUT);
    cy_future_t* const fut      = cy_publish_reliable(pub, deadline, msg);
    TEST_ASSERT_NOT_NULL(fut);

    const std::size_t sends_before_spin = platform.reliable_multicast_count;
    spin_to(platform, deadline + 1);
    assert_publish_state(fut, true, CY_ERR_DELIVERY);
    TEST_ASSERT_EQUAL_size_t(sends_before_spin, platform.reliable_multicast_count);

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    test_end(platform);
}

void test_scheduler_lag_near_deadline_clamps_multicast_retry_deadline()
{
    test_platform_t platform{};
    test_begin(platform);

    cy_publisher_t* const pub = setup_publisher(platform, "reliable/scheduler_lag_near_deadline_clamps_multicast");

    const cy_bytes_t   msg      = { .size = 1U, .data = "\xD3", .next = nullptr };
    const cy_us_t      deadline = platform.now + (5 * ACK_TIMEOUT);
    cy_future_t* const fut      = cy_publish_reliable(pub, deadline, msg);
    TEST_ASSERT_NOT_NULL(fut);

    const std::size_t sends_before_spin = platform.reliable_multicast_count;
    spin_to(platform, deadline - ACK_TIMEOUT + 1);
    assert_future_state(fut, false, CY_ERR_LAG);
    TEST_ASSERT_EQUAL_size_t(sends_before_spin + 1U, platform.reliable_multicast_count);
    TEST_ASSERT_EQUAL_INT64(deadline, platform.last_reliable_multicast_deadline);

    spin_to(platform, deadline + 1);
    assert_publish_state(fut, true, CY_ERR_DELIVERY);

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    test_end(platform);
}

void test_scheduler_lag_near_deadline_no_associations_ack_still_succeeds()
{
    test_platform_t platform{};
    test_begin(platform);

    static const char* const topic_name = "reliable/scheduler_lag_near_deadline_no_assoc_ack_succeeds";
    cy_publisher_t* const    pub        = setup_publisher(platform, topic_name);

    const cy_bytes_t    msg      = { .size = 1U, .data = "\xD4", .next = nullptr };
    const cy_us_t       deadline = platform.now + (5 * ACK_TIMEOUT);
    cy_future_t* const  fut      = cy_publish_reliable(pub, deadline, msg);
    const std::uint64_t tag      = captured_tag(platform);
    const std::uint64_t hash     = topic_hash_for(platform, topic_name);
    TEST_ASSERT_NOT_NULL(fut);

    spin_to(platform, deadline - ACK_TIMEOUT + 1);
    assert_future_state(fut, false, CY_ERR_LAG);
    TEST_ASSERT_EQUAL_INT64(deadline, platform.last_reliable_multicast_deadline);

    dispatch_ack(&platform, tag, hash, UINT64_C(0xD401), platform.now);
    assert_publish_state(fut, true, CY_OK);

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    test_end(platform);
}

void test_scheduler_lag_near_deadline_single_remaining_uses_unicast_and_clamps_deadline()
{
    test_platform_t platform{};
    test_begin(platform);

    static const char* const topic_name = "reliable/scheduler_lag_near_deadline_single_remaining_unicast";
    cy_publisher_t* const    pub        = setup_publisher(platform, topic_name);
    build_association(platform, pub, topic_name, UINT64_C(0xD501));
    build_association(platform, pub, topic_name, UINT64_C(0xD502));

    const cy_bytes_t    msg      = { .size = 1U, .data = "\xD5", .next = nullptr };
    const cy_us_t       deadline = platform.now + (5 * ACK_TIMEOUT);
    cy_future_t* const  fut      = cy_publish_reliable(pub, deadline, msg);
    const std::uint64_t tag      = captured_tag(platform);
    const std::uint64_t hash     = topic_hash_for(platform, topic_name);
    TEST_ASSERT_NOT_NULL(fut);

    dispatch_ack(&platform, tag, hash, UINT64_C(0xD501), platform.now);
    assert_future_state(fut, false, CY_OK);

    const std::size_t unicast_before_spin = platform.unicast_count;
    spin_to(platform, deadline - ACK_TIMEOUT + 1);
    assert_future_state(fut, false, CY_ERR_LAG);
    TEST_ASSERT_TRUE(platform.unicast_count > unicast_before_spin);
    TEST_ASSERT_EQUAL_INT64(deadline, platform.last_reliable_unicast_deadline);

    spin_to(platform, deadline + 1);
    assert_publish_state(fut, true, CY_OK);

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    test_end(platform);
}

void test_scheduler_lag_near_deadline_single_remaining_ack_after_lag_succeeds()
{
    test_platform_t platform{};
    test_begin(platform);

    static const char* const topic_name = "reliable/scheduler_lag_near_deadline_single_remaining_ack_succeeds";
    cy_publisher_t* const    pub        = setup_publisher(platform, topic_name);
    build_association(platform, pub, topic_name, UINT64_C(0xD601));
    build_association(platform, pub, topic_name, UINT64_C(0xD602));

    const cy_bytes_t    msg      = { .size = 1U, .data = "\xD6", .next = nullptr };
    const cy_us_t       deadline = platform.now + (5 * ACK_TIMEOUT);
    cy_future_t* const  fut      = cy_publish_reliable(pub, deadline, msg);
    const std::uint64_t tag      = captured_tag(platform);
    const std::uint64_t hash     = topic_hash_for(platform, topic_name);
    TEST_ASSERT_NOT_NULL(fut);

    dispatch_ack(&platform, tag, hash, UINT64_C(0xD601), platform.now);
    assert_future_state(fut, false, CY_OK);

    spin_to(platform, deadline - ACK_TIMEOUT + 1);
    assert_future_state(fut, false, CY_ERR_LAG);
    TEST_ASSERT_EQUAL_INT64(deadline, platform.last_reliable_unicast_deadline);

    dispatch_ack(&platform, tag, hash, UINT64_C(0xD602), platform.now);
    assert_publish_state(fut, true, CY_OK);

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    test_end(platform);
}

void test_future_destroy_pending_cancels()
{
    test_platform_t platform{};
    test_begin(platform);

    cy_publisher_t* const pub = setup_publisher(platform, "reliable/future_destroy_pending_cancels");

    const cy_bytes_t   msg      = { .size = 1U, .data = "\xAE", .next = nullptr };
    const cy_us_t      deadline = platform.now + (5 * ACK_TIMEOUT);
    cy_future_t* const fut      = cy_publish_reliable(pub, deadline, msg);
    TEST_ASSERT_NOT_NULL(fut);

    const std::size_t sends_before_destroy = platform.reliable_multicast_count;
    cy_future_destroy(fut);

    spin_to(platform, platform.now + (10 * ACK_TIMEOUT));
    TEST_ASSERT_EQUAL_size_t(sends_before_destroy, platform.reliable_multicast_count);

    cy_unadvertise(pub);
    test_end(platform);
}

void test_future_callback_on_success()
{
    test_platform_t platform{};
    test_begin(platform);
    callback_capture_t capture{};

    static const char* const topic_name = "reliable/future_callback_on_success";
    cy_publisher_t* const    pub        = setup_publisher(platform, topic_name);

    const cy_bytes_t    msg  = { .size = 1U, .data = "\xAF", .next = nullptr };
    cy_future_t* const  fut  = cy_publish_reliable(pub, platform.now + 1'000'000, msg);
    const std::uint64_t tag  = captured_tag(platform);
    const std::uint64_t hash = topic_hash_for(platform, topic_name);
    TEST_ASSERT_NOT_NULL(fut);

    callback_capture_bind(fut, capture);
    cy_future_callback_set(fut, on_done_capture);
    dispatch_ack(&platform, tag, hash, UINT64_C(0x5050), platform.now);

    TEST_ASSERT_TRUE(capture.called);
    TEST_ASSERT_TRUE(capture.done);
    TEST_ASSERT_EQUAL_INT(CY_OK, capture.error);

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    test_end(platform);
}

void test_future_callback_on_timeout()
{
    test_platform_t platform{};
    test_begin(platform);
    callback_capture_t capture{};

    cy_publisher_t* const pub = setup_publisher(platform, "reliable/future_callback_on_timeout");

    const cy_bytes_t   msg      = { .size = 1U, .data = "\xB0", .next = nullptr };
    const cy_us_t      deadline = platform.now + ACK_TIMEOUT;
    cy_future_t* const fut      = cy_publish_reliable(pub, deadline, msg);
    TEST_ASSERT_NOT_NULL(fut);

    callback_capture_bind(fut, capture);
    cy_future_callback_set(fut, on_done_capture);
    spin_to(platform, deadline + 1);

    TEST_ASSERT_TRUE(capture.called);
    TEST_ASSERT_TRUE(capture.done);
    TEST_ASSERT_EQUAL_INT(CY_ERR_DELIVERY, capture.error);

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    test_end(platform);
}

void test_future_callback_set_after_completion()
{
    test_platform_t platform{};
    test_begin(platform);
    callback_capture_t capture{};

    static const char* const topic_name = "reliable/future_callback_set_after_completion";
    cy_publisher_t* const    pub        = setup_publisher(platform, topic_name);

    const cy_bytes_t    msg  = { .size = 1U, .data = "\xB1", .next = nullptr };
    cy_future_t* const  fut  = cy_publish_reliable(pub, platform.now + 1'000'000, msg);
    const std::uint64_t tag  = captured_tag(platform);
    const std::uint64_t hash = topic_hash_for(platform, topic_name);
    TEST_ASSERT_NOT_NULL(fut);

    callback_capture_bind(fut, capture);
    dispatch_ack(&platform, tag, hash, UINT64_C(0x5151), platform.now);
    assert_publish_state(fut, true, CY_OK);

    callback_capture_reset(capture);
    cy_future_callback_set(fut, on_done_capture);
    TEST_ASSERT_TRUE(capture.called);
    TEST_ASSERT_TRUE(capture.done);
    TEST_ASSERT_EQUAL_INT(CY_OK, capture.error);

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    test_end(platform);
}

void test_future_auto_destroy_callback()
{
    test_platform_t platform{};
    test_begin(platform);

    static const char* const topic_name = "reliable/future_auto_destroy_callback";
    cy_publisher_t* const    pub        = setup_publisher(platform, topic_name);

    const cy_bytes_t    msg  = { .size = 1U, .data = "\xB2", .next = nullptr };
    cy_future_t* const  fut  = cy_publish_reliable(pub, platform.now + 1'000'000, msg);
    const std::uint64_t tag  = captured_tag(platform);
    const std::uint64_t hash = topic_hash_for(platform, topic_name);
    TEST_ASSERT_NOT_NULL(fut);

    cy_future_callback_set(fut, cy_future_destroy);
    dispatch_ack(&platform, tag, hash, UINT64_C(0x5252), platform.now);

    cy_unadvertise(pub);
    test_end(platform);
}

void test_future_context_set_get()
{
    test_platform_t platform{};
    test_begin(platform);

    cy_publisher_t* const pub = setup_publisher(platform, "reliable/future_context_set_get");

    const cy_bytes_t   msg = { .size = 1U, .data = "\xB3", .next = nullptr };
    cy_future_t* const fut = cy_publish_reliable(pub, platform.now + 1'000'000, msg);
    TEST_ASSERT_NOT_NULL(fut);

    int               marker = 123;
    cy_user_context_t ctx    = CY_USER_CONTEXT_EMPTY;
    ctx.ptr[0]               = &marker;
    cy_future_context_set(fut, ctx);
    const cy_user_context_t got = cy_future_context(fut);
    TEST_ASSERT_EQUAL_PTR(&marker, got.ptr[0]);

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    test_end(platform);
}

void test_future_status_success_after_ack()
{
    test_platform_t platform{};
    test_begin(platform);

    static const char* const topic_name = "reliable/future_status_success_after_ack";
    cy_publisher_t* const    pub        = setup_publisher(platform, topic_name);

    const cy_bytes_t    msg  = { .size = 1U, .data = "\xB4", .next = nullptr };
    cy_future_t* const  fut  = cy_publish_reliable(pub, platform.now + 1'000'000, msg);
    const std::uint64_t tag  = captured_tag(platform);
    const std::uint64_t hash = topic_hash_for(platform, topic_name);
    TEST_ASSERT_NOT_NULL(fut);

    dispatch_ack(&platform, tag, hash, UINT64_C(0x5353), platform.now);
    assert_publish_state(fut, true, CY_OK);

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    test_end(platform);
}

void test_multiple_concurrent_futures()
{
    test_platform_t platform{};
    test_begin(platform);

    static const char* const topic_name = "reliable/multiple_concurrent_futures";
    cy_publisher_t* const    pub        = setup_publisher(platform, topic_name);

    const cy_bytes_t   msg      = { .size = 1U, .data = "\xB6", .next = nullptr };
    const cy_us_t      deadline = platform.now + ACK_TIMEOUT;
    cy_future_t* const fut1     = cy_publish_reliable(pub, deadline, msg);
    TEST_ASSERT_NOT_NULL(fut1);
    const std::uint64_t tag1 = captured_tag(platform);

    cy_future_t* const fut2 = cy_publish_reliable(pub, deadline, msg);
    TEST_ASSERT_NOT_NULL(fut2);

    assert_future_state(fut1, false, CY_OK);
    assert_future_state(fut2, false, CY_OK);

    const std::uint64_t hash = topic_hash_for(platform, topic_name);
    dispatch_ack(&platform, tag1, hash, UINT64_C(0xBEEF), platform.now);
    assert_publish_state(fut1, true, CY_OK);
    assert_future_state(fut2, false, CY_OK);

    spin_to(platform, deadline + 1);
    assert_publish_state(fut2, true, CY_ERR_DELIVERY);

    cy_future_destroy(fut1);
    cy_future_destroy(fut2);
    cy_unadvertise(pub);
    test_end(platform);
}

void test_ack_builds_association()
{
    test_platform_t platform{};
    test_begin(platform);

    static const char* const topic_name = "reliable/ack_builds_association";
    cy_publisher_t* const    pub        = setup_publisher(platform, topic_name);

    const cy_bytes_t msg = { .size = 1U, .data = "\xB7", .next = nullptr };

    cy_future_t* const fut1 = cy_publish_reliable(pub, platform.now + 1'000'000, msg);
    TEST_ASSERT_NOT_NULL(fut1);
    const std::uint64_t tag1 = captured_tag(platform);
    const std::uint64_t hash = topic_hash_for(platform, topic_name);
    dispatch_ack(&platform, tag1, hash, UINT64_C(0xAAAA), platform.now);
    assert_publish_state(fut1, true, CY_OK);
    cy_future_destroy(fut1);

    cy_future_t* const fut2 = cy_publish_reliable(pub, platform.now + 1'000'000, msg);
    TEST_ASSERT_NOT_NULL(fut2);
    assert_future_state(fut2, false, CY_OK);
    const std::uint64_t tag2 = captured_tag(platform);
    dispatch_ack(&platform, tag2, hash, UINT64_C(0xAAAA), platform.now);
    assert_publish_state(fut2, true, CY_OK);
    cy_future_destroy(fut2);

    cy_unadvertise(pub);
    test_end(platform);
}

void test_ack_from_unknown_remote_still_succeeds()
{
    test_platform_t platform{};
    test_begin(platform);

    static const char* const topic_name = "reliable/ack_from_unknown_remote_still_succeeds";
    cy_publisher_t* const    pub        = setup_publisher(platform, topic_name);
    build_association(platform, pub, topic_name, UINT64_C(0xBBBB));

    const cy_bytes_t    msg      = { .size = 1U, .data = "\xB8", .next = nullptr };
    const cy_us_t       deadline = platform.now + ACK_TIMEOUT;
    cy_future_t* const  fut      = cy_publish_reliable(pub, deadline, msg);
    const std::uint64_t tag      = captured_tag(platform);
    const std::uint64_t hash     = topic_hash_for(platform, topic_name);
    TEST_ASSERT_NOT_NULL(fut);

    dispatch_ack(&platform, tag, hash, UINT64_C(0xCCCC), platform.now);
    assert_future_state(fut, false, CY_OK);

    spin_to(platform, deadline + 1);
    assert_publish_state(fut, true, CY_OK);

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    test_end(platform);
}

/// If there is no memory to remember the remote, the message is still delivered.
void test_ack_oom_still_succeeds()
{
    test_platform_t platform{};
    test_begin(platform);

    static const char* const topic_name = "reliable/ack_oom_still_succeeds";
    cy_publisher_t* const    pub        = setup_publisher(platform, topic_name);
    const cy_bytes_t         msg        = { .size = 1U, .data = "\xB9", .next = nullptr };
    const std::uint64_t      hash       = topic_hash_for(platform, topic_name);
    platform.expected_async_error       = CY_ERR_MEMORY;

    // No known subscribers.
    cy_future_t* fut = cy_publish_reliable(pub, platform.now + 1'000'000, msg);
    TEST_ASSERT_NOT_NULL(fut);
    platform_set_fail_after(&platform, 0U);
    dispatch_ack(&platform, captured_tag(platform), hash, UINT64_C(0xAAAA), platform.now);
    platform_set_fail_after(&platform, std::numeric_limits<std::size_t>::max());
    TEST_ASSERT_EQUAL_size_t(1U, platform.async_error_count);
    assert_publish_state(fut, true, CY_OK);
    cy_future_destroy(fut);

    // The known subscriber does not respond, but the new one does.
    platform.expected_async_error = CY_OK;
    build_association(platform, pub, topic_name, UINT64_C(0xBBBB));
    platform.expected_async_error = CY_ERR_MEMORY;
    const cy_us_t deadline        = platform.now + 1'000'000;
    fut                           = cy_publish_reliable(pub, deadline, msg);
    TEST_ASSERT_NOT_NULL(fut);
    platform_set_fail_after(&platform, 0U);
    dispatch_ack(&platform, captured_tag(platform), hash, UINT64_C(0xCCCC), platform.now);
    platform_set_fail_after(&platform, std::numeric_limits<std::size_t>::max());
    TEST_ASSERT_EQUAL_size_t(2U, platform.async_error_count);
    assert_publish_state(fut, false, CY_OK); // Still waiting for the known one.
    spin_to(platform, deadline + 1);
    assert_publish_state(fut, true, CY_OK);
    cy_future_destroy(fut);

    cy_unadvertise(pub);
    test_end(platform);
}

void test_duplicate_ack_from_same_remote()
{
    test_platform_t platform{};
    test_begin(platform);

    static const char* const topic_name = "reliable/duplicate_ack_from_same_remote";
    cy_publisher_t* const    pub        = setup_publisher(platform, topic_name);
    build_association(platform, pub, topic_name, UINT64_C(0xDDDD));

    const cy_bytes_t    msg  = { .size = 1U, .data = "\xB9", .next = nullptr };
    cy_future_t* const  fut  = cy_publish_reliable(pub, platform.now + 1'000'000, msg);
    const std::uint64_t tag  = captured_tag(platform);
    const std::uint64_t hash = topic_hash_for(platform, topic_name);
    TEST_ASSERT_NOT_NULL(fut);

    dispatch_ack(&platform, tag, hash, UINT64_C(0xDDDD), platform.now);
    assert_publish_state(fut, true, CY_OK);
    cy_future_destroy(fut);

    dispatch_ack(&platform, tag, hash, UINT64_C(0xDDDD), platform.now);

    cy_unadvertise(pub);
    test_end(platform);
}

void test_duplicate_ack_while_pending()
{
    test_platform_t platform{};
    test_begin(platform);

    static const char* const topic_name = "reliable/duplicate_ack_while_pending";
    cy_publisher_t* const    pub        = setup_publisher(platform, topic_name);
    build_association(platform, pub, topic_name, UINT64_C(0xDA01));
    build_association(platform, pub, topic_name, UINT64_C(0xDA02));

    const cy_bytes_t    msg  = { .size = 1U, .data = "\xC4", .next = nullptr };
    cy_future_t* const  fut  = cy_publish_reliable(pub, platform.now + 1'000'000, msg);
    const std::uint64_t tag  = captured_tag(platform);
    const std::uint64_t hash = topic_hash_for(platform, topic_name);
    TEST_ASSERT_NOT_NULL(fut);

    dispatch_ack(&platform, tag, hash, UINT64_C(0xDA01), platform.now);
    assert_future_state(fut, false, CY_OK);
    dispatch_ack(&platform, tag, hash, UINT64_C(0xDA01), platform.now);
    assert_future_state(fut, false, CY_OK);
    dispatch_ack(&platform, tag, hash, UINT64_C(0xDA02), platform.now);
    assert_publish_state(fut, true, CY_OK);

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    test_end(platform);
}

void test_ack_future_seqno_ignored()
{
    test_platform_t platform{};
    test_begin(platform);

    static const char* const topic_name = "reliable/ack_future_seqno_ignored";
    cy_publisher_t* const    pub        = setup_publisher(platform, topic_name);

    const cy_bytes_t    msg  = { .size = 1U, .data = "\xBA", .next = nullptr };
    cy_future_t* const  fut  = cy_publish_reliable(pub, platform.now + 1'000'000, msg);
    const std::uint64_t tag  = captured_tag(platform);
    const std::uint64_t hash = topic_hash_for(platform, topic_name);
    TEST_ASSERT_NOT_NULL(fut);

    dispatch_ack(&platform, tag + 100U, hash, UINT64_C(0xA0A0), platform.now);
    assert_future_state(fut, false, CY_OK);

    dispatch_ack(&platform, tag, hash, UINT64_C(0xA0A0), platform.now);
    assert_publish_state(fut, true, CY_OK);

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    test_end(platform);
}

void test_ack_invalid_seqno_ignored()
{
    test_platform_t platform{};
    test_begin(platform);

    static const char* const topic_name = "reliable/ack_invalid_seqno_ignored";
    cy_publisher_t* const    pub        = setup_publisher(platform, topic_name);

    const cy_bytes_t    msg  = { .size = 1U, .data = "\xBB", .next = nullptr };
    cy_future_t* const  fut  = cy_publish_reliable(pub, platform.now + 1'000'000, msg);
    const std::uint64_t tag  = captured_tag(platform);
    const std::uint64_t hash = topic_hash_for(platform, topic_name);
    TEST_ASSERT_NOT_NULL(fut);

    dispatch_ack(&platform, tag - 1U, hash, UINT64_C(0xA1A1), platform.now);
    assert_future_state(fut, false, CY_OK);

    dispatch_ack(&platform, tag, hash, UINT64_C(0xA1A1), platform.now);
    assert_publish_state(fut, true, CY_OK);

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    test_end(platform);
}

void test_ack_incompatibility_rejected()
{
    test_platform_t platform{};
    test_begin(platform);

    static const char* const topic_name = "reliable/ack_incompatibility_rejected";
    cy_publisher_t* const    pub        = setup_publisher(platform, topic_name);

    const cy_bytes_t    msg  = { .size = 1U, .data = "\xBC", .next = nullptr };
    cy_future_t* const  fut  = cy_publish_reliable(pub, platform.now + 1'000'000, msg);
    const std::uint64_t tag  = captured_tag(platform);
    const std::uint64_t hash = topic_hash_for(platform, topic_name);
    TEST_ASSERT_NOT_NULL(fut);

    dispatch_ack_with_incompatibility(&platform, tag, hash, UINT64_C(0xA2A2), platform.now, 1U);
    assert_future_state(fut, false, CY_OK);
    dispatch_ack(&platform, tag, hash, UINT64_C(0xA2A2), platform.now);
    assert_publish_state(fut, true, CY_OK);

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    test_end(platform);
}

void test_ack_orphan_topic_hash_is_ignored()
{
    test_platform_t platform{};
    test_begin(platform);

    static const char* const topic_name = "reliable/ack_orphan_topic_hash_is_ignored";
    cy_publisher_t* const    pub        = setup_publisher(platform, topic_name);

    const cy_bytes_t    msg         = { .size = 1U, .data = "\xBD", .next = nullptr };
    cy_future_t* const  fut         = cy_publish_reliable(pub, platform.now + 1'000'000, msg);
    const std::uint64_t tag         = captured_tag(platform);
    const std::uint64_t hash        = topic_hash_for(platform, topic_name);
    const std::uint64_t orphan_hash = hash + UINT64_C(0x100000);
    TEST_ASSERT_NOT_NULL(fut);

    dispatch_ack(&platform, tag, orphan_hash, UINT64_C(0xA3A3), platform.now);
    assert_future_state(fut, false, CY_OK);
    dispatch_ack(&platform, tag, hash, UINT64_C(0xA3A3), platform.now);
    assert_publish_state(fut, true, CY_OK);

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    test_end(platform);
}

void test_send_message_ack_error_path()
{
    test_platform_t platform{};
    test_begin(platform);

    static const char* const topic_name = "reliable/send_message_ack_error_path";
    cy_future_t* const       sub        = cy_subscribe(platform.cy, cy_str(topic_name), 16U);
    TEST_ASSERT_NOT_NULL(sub);

    const std::uint64_t                          hash = topic_hash_for(platform, topic_name);
    std::array<unsigned char, header_bytes + 1U> wire{};
    make_message_header(wire.data(), 1U, 1U, hash);
    wire[header_bytes] = 0x5AU;

    cy_message_t* const msg = cy_test_message_make(&platform.message_heap, wire.data(), wire.size());
    TEST_ASSERT_NOT_NULL(msg);

    cy_message_ts_t message{};
    message.timestamp = platform.now;
    message.content   = msg;

    const cy_lane_t lane = { .id = UINT64_C(0xED01), .ctx = { { 0 } }, .prio = cy_prio_nominal };

    const std::size_t unicast_count_before = platform.unicast_count;
    platform.fail_next_unicast_send        = true;
    platform.expected_async_error          = CY_ERR_MEDIA;
    cy_on_message(&platform.platform, lane, nullptr, message);
    TEST_ASSERT_EQUAL_size_t(1U, platform.async_error_count);
    TEST_ASSERT_EQUAL_PTR(cy_topic_find_by_hash(platform.cy, hash), platform.last_async_error_topic);
    message.timestamp += 1;

    std::array<unsigned char, header_bytes + 1U> wire_ok{};
    make_message_header(wire_ok.data(), 1U, 2U, hash);
    wire_ok[header_bytes]      = 0x5BU;
    cy_message_t* const msg_ok = cy_test_message_make(&platform.message_heap, wire_ok.data(), wire_ok.size());
    TEST_ASSERT_NOT_NULL(msg_ok);
    message.content = msg_ok;
    cy_on_message(&platform.platform, lane, nullptr, message);

    TEST_ASSERT_EQUAL_size_t(unicast_count_before + 2U, platform.unicast_count);
    TEST_ASSERT_FALSE(platform.fail_next_unicast_send);
    TEST_ASSERT_EQUAL_size_t(1U, platform.async_error_count);

    cy_future_destroy(sub);
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_once(platform.cy));

    test_end(platform);
}

void test_oom_future_alloc()
{
    test_platform_t platform{};
    test_begin(platform);

    cy_publisher_t* const pub = setup_publisher(platform, "reliable/oom_future_alloc");
    platform_set_fail_after(&platform, 0U);

    const cy_bytes_t msg = { .size = 1U, .data = "\xBC", .next = nullptr };
    TEST_ASSERT_NULL(cy_publish_reliable(pub, platform.now + 1'000'000, msg));

    cy_unadvertise(pub);
    test_end(platform);
}

void test_oom_bitmap_alloc()
{
    test_platform_t platform{};
    test_begin(platform);

    static const char* const topic_name = "reliable/oom_bitmap_alloc";
    cy_publisher_t* const    pub        = setup_publisher(platform, topic_name);
    build_association(platform, pub, topic_name, UINT64_C(0xEEEE));
    platform_set_fail_after(&platform, 1U);

    const cy_bytes_t msg = { .size = 1U, .data = "\xBD", .next = nullptr };
    TEST_ASSERT_NULL(cy_publish_reliable(pub, platform.now + 1'000'000, msg));

    cy_unadvertise(pub);
    test_end(platform);
}

void test_oom_bytes_dup()
{
    test_platform_t platform{};
    test_begin(platform);

    static const char* const topic_name = "reliable/oom_bytes_dup";
    cy_publisher_t* const    pub        = setup_publisher(platform, topic_name);
    build_association(platform, pub, topic_name, UINT64_C(0xEFEF));
    platform_set_fail_after(&platform, 2U);

    const cy_bytes_t msg = { .size = 1U, .data = "\xBE", .next = nullptr };
    TEST_ASSERT_NULL(cy_publish_reliable(pub, platform.now + (5 * ACK_TIMEOUT), msg));

    cy_unadvertise(pub);
    test_end(platform);
}

void test_empty_message()
{
    test_platform_t platform{};
    test_begin(platform);

    static const char* const topic_name = "reliable/empty_message";
    cy_publisher_t* const    pub        = setup_publisher(platform, topic_name);

    const cy_bytes_t    msg  = { .size = 0U, .data = nullptr, .next = nullptr };
    cy_future_t* const  fut  = cy_publish_reliable(pub, platform.now + 1'000'000, msg);
    const std::uint64_t tag  = captured_tag(platform);
    const std::uint64_t hash = topic_hash_for(platform, topic_name);
    TEST_ASSERT_NOT_NULL(fut);

    dispatch_ack(&platform, tag, hash, UINT64_C(0xF0F0), platform.now);
    assert_publish_state(fut, true, CY_OK);

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    test_end(platform);
}

void test_association_eviction_on_slack()
{
    test_platform_t platform{};
    test_begin(platform);

    static const char* const topic_name = "reliable/association_eviction_on_slack";
    cy_publisher_t* const    pub        = setup_publisher(platform, topic_name);
    build_association(platform, pub, topic_name, UINT64_C(0xFFFF));

    const std::size_t assoc_slack_limit = 2U;
    const cy_bytes_t  msg               = { .size = 1U, .data = "\xBF", .next = nullptr };
    for (std::size_t i = 0U; i < assoc_slack_limit; i++) {
        const cy_us_t      deadline = platform.now + ACK_TIMEOUT;
        cy_future_t* const fut      = cy_publish_reliable(pub, deadline, msg);
        TEST_ASSERT_NOT_NULL(fut);

        spin_to(platform, deadline + 1);
        assert_publish_state(fut, true, CY_ERR_DELIVERY);
        cy_future_destroy(fut);
    }

    const cy_us_t      deadline = platform.now + (5 * ACK_TIMEOUT);
    cy_future_t* const fut      = cy_publish_reliable(pub, deadline, msg);
    TEST_ASSERT_NOT_NULL(fut);
    const std::uint64_t tag  = captured_tag(platform);
    const std::uint64_t hash = topic_hash_for(platform, topic_name);

    dispatch_ack(&platform, tag, hash, UINT64_C(0x9999), platform.now);
    assert_publish_state(fut, true, CY_OK);

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    test_end(platform);
}

void test_association_at_slack_limit_is_skipped()
{
    test_platform_t platform{};
    test_begin(platform);

    static const char* const topic_name = "reliable/association_at_slack_limit_is_skipped";
    cy_publisher_t* const    pub        = setup_publisher(platform, topic_name);
    build_association(platform, pub, topic_name, UINT64_C(0xCAFE));

    const cy_bytes_t msg = { .size = 1U, .data = "\xC3", .next = nullptr };

    const cy_us_t      deadline_1 = platform.now + ACK_TIMEOUT;
    const cy_us_t      deadline_2 = platform.now + (2 * ACK_TIMEOUT);
    cy_future_t* const fut_1      = cy_publish_reliable(pub, deadline_1, msg);
    cy_future_t* const fut_2      = cy_publish_reliable(pub, deadline_2, msg);
    TEST_ASSERT_NOT_NULL(fut_1);
    TEST_ASSERT_NOT_NULL(fut_2);

    spin_to(platform, deadline_1 + 1);
    assert_publish_state(fut_1, true, CY_ERR_DELIVERY);
    assert_future_state(fut_2, false, CY_OK);

    const cy_us_t      deadline_3 = platform.now + (2 * ACK_TIMEOUT);
    cy_future_t* const fut_3      = cy_publish_reliable(pub, deadline_3, msg);
    TEST_ASSERT_NOT_NULL(fut_3);
    assert_future_state(fut_3, false, CY_OK);

    spin_to(platform, deadline_2 + 1);
    assert_publish_state(fut_2, true, CY_ERR_DELIVERY);

    cy_future_t* const  fut_4 = cy_publish_reliable(pub, platform.now + ACK_TIMEOUT, msg);
    const std::uint64_t tag_4 = captured_tag(platform);
    const std::uint64_t hash  = topic_hash_for(platform, topic_name);
    TEST_ASSERT_NOT_NULL(fut_4);

    dispatch_ack(&platform, tag_4, hash, UINT64_C(0xBADA), platform.now);
    assert_publish_state(fut_4, true, CY_OK);

    cy_future_destroy(fut_1);
    cy_future_destroy(fut_2);
    cy_future_destroy(fut_3);
    cy_future_destroy(fut_4);
    cy_unadvertise(pub);
    test_end(platform);
}
/// A NACK arriving for a remote that has no existing association: on_message_ack() calls cavl2_find_or_insert
/// with NULL factory (since positive==false), which returns NULL. The else branch at line 4549 is triggered.
/// This covers line 4549 (NACK for unassociated remote).
void test_nack_from_unassociated_remote()
{
    test_platform_t platform{};
    test_begin(platform);

    static const char* const topic_name = "reliable/nack_unassociated";
    cy_publisher_t* const    pub        = setup_publisher(platform, topic_name);
    const std::uint64_t      hash       = topic_hash_for(platform, topic_name);

    // Publish a reliable message so there is a valid seqno range to reference.
    const cy_bytes_t    msg = { .size = 1U, .data = "\xAB", .next = nullptr };
    cy_future_t* const  fut = cy_publish_reliable(pub, platform.now + 1'000'000, msg);
    const std::uint64_t tag = captured_tag(platform);
    TEST_ASSERT_NOT_NULL(fut);

    // Dispatch a NACK (type 3) from a remote that has never sent an ACK -- no association exists.
    // Wire format for NACK: [0]=3(type), [4..7]=0(incompatibility), [8..15]=hash, [16..23]=tag.
    std::array<unsigned char, header_bytes> wire{};
    wire[0] = 3U; // header_msg_nack
    for (std::size_t i = 0U; i < 8U; i++) {
        wire.at(8U + i)  = static_cast<unsigned char>((hash >> (i * 8U)) & 0xFFU);
        wire.at(16U + i) = static_cast<unsigned char>((tag >> (i * 8U)) & 0xFFU);
    }

    cy_message_t* const nack_msg = cy_test_message_make(&platform.message_heap, wire.data(), wire.size());
    TEST_ASSERT_NOT_NULL(nack_msg);

    cy_message_ts_t message{};
    message.timestamp = platform.now;
    message.content   = nack_msg;

    const cy_lane_t lane = { .id = UINT64_C(0xFADE), .ctx = { { 0 } }, .prio = cy_prio_nominal };
    cy_on_message(&platform.platform, lane, nullptr, message);

    // The future should still be pending -- a NACK from an unassociated remote has no effect on delivery.
    assert_future_state(fut, false, CY_OK);

    // Now ACK from a different remote to complete the future.
    dispatch_ack(&platform, tag, hash, UINT64_C(0xAAAA), platform.now);
    assert_publish_state(fut, true, CY_OK);

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    test_end(platform);
}

/// When a reliable response is received and the unicast send fails while sending the response ACK,
/// the error should be reported via diagnostics but processing should continue.
void test_response_ack_unicast_failure()
{
    test_platform_t platform{};
    test_begin(platform);

    // Create a publisher that expects responses (cy_advertise_client).
    cy_publisher_t* const pub = cy_advertise_client(platform.cy, cy_str("reliable/rsp/ack/fail"), 256U);
    TEST_ASSERT_NOT_NULL(pub);
    cy_ack_timeout_set(pub, ACK_TIMEOUT, 0);

    const std::uint64_t hash = topic_hash_for(platform, "reliable/rsp/ack/fail");

    // Send a request.
    const cy_bytes_t    msg = { .size = 1U, .data = "\xCD", .next = nullptr };
    cy_future_t* const  req = cy_request(pub, platform.now + 1'000'000, 500'000, msg);
    const std::uint64_t tag = captured_tag(platform);
    TEST_ASSERT_NOT_NULL(req);

    // ACK the request first.
    dispatch_ack(&platform, tag, hash, UINT64_C(0xBEEF), platform.now);

    // Now simulate a reliable response (type 5 = header_rsp_rel) arriving from the remote.
    // Wire format: [0]=type(5), [1]=tag_byte(0), [2..6]=seqno(0), [8..15]=hash, [16..23]=message_tag.
    std::array<unsigned char, header_bytes + 4U> rsp_wire{};
    rsp_wire[0] = 5U; // header_rsp_rel
    rsp_wire[1] = 0U; // tag byte
    // seqno = 0 (5 bytes LE at offset 2..6), already zero
    for (std::size_t i = 0U; i < 8U; i++) {
        rsp_wire.at(8U + i)  = static_cast<unsigned char>((hash >> (i * 8U)) & 0xFFU);
        rsp_wire.at(16U + i) = static_cast<unsigned char>((tag >> (i * 8U)) & 0xFFU);
    }
    rsp_wire[header_bytes]     = 0xEEU; // payload
    rsp_wire[header_bytes + 1] = 0xFFU;

    // Make the unicast send fail for the response ACK.
    platform.fail_next_unicast_send = true;
    platform.expected_async_error   = CY_ERR_MEDIA;

    cy_message_t* const rsp_msg = cy_test_message_make(&platform.message_heap, rsp_wire.data(), rsp_wire.size());
    TEST_ASSERT_NOT_NULL(rsp_msg);

    cy_message_ts_t rsp_mts{};
    rsp_mts.timestamp = platform.now + 1;
    rsp_mts.content   = rsp_msg;

    const cy_lane_t rsp_lane = { .id = UINT64_C(0xBEEF), .ctx = { { 0 } }, .prio = cy_prio_nominal };
    cy_on_message(&platform.platform, rsp_lane, nullptr, rsp_mts);

    // The unicast send was attempted (and failed) -- verify the count was incremented.
    TEST_ASSERT_TRUE(platform.unicast_count > 0U);
    TEST_ASSERT_FALSE(platform.fail_next_unicast_send); // The flag was consumed.
    TEST_ASSERT_EQUAL_size_t(1U, platform.async_error_count);
    TEST_ASSERT_EQUAL_PTR(cy_topic_find_by_hash(platform.cy, hash), platform.last_async_error_topic);

    // The request future should still have received the response despite the ACK send failure.
    TEST_ASSERT_TRUE(cy_is_request(req));

    cy_future_destroy(req);
    cy_unadvertise(pub);
    test_end(platform);
}

// Every byte is checked. The retransmissions are made when the counter has already moved on.
void test_message_header_layout()
{
    for (const std::uint64_t baseline : { UINT64_C(0x0123456789ABCDEF), UINT64_MAX - 5U }) { // The latter wraps around.
        test_platform_t platform{};
        test_begin(platform);
        static std::uint64_t random{};
        random                 = baseline;
        platform.vtable.random = [](cy_platform_t*) -> std::uint64_t { return random; };

        // All publishers on the topic share the counter.
        static const char* const     topic_name = "reliable/header_layout";
        cy_publisher_t* const        pub_a      = setup_publisher(platform, topic_name);
        cy_publisher_t* const        pub_b      = setup_publisher(platform, topic_name);
        cy_publisher_t* const        pub_c      = cy_advertise_client(platform.cy, cy_str(topic_name), 64U);
        const std::uint64_t          hash       = topic_hash_for(platform, topic_name);
        const cy_bytes_t             msg        = { .size = 1U, .data = "\xCE", .next = nullptr };
        constexpr cy_us_t            deadline   = 10 * ACK_TIMEOUT;
        const std::vector<header_t>& headers    = platform.message_headers;
        std::vector<cy_future_t*>    futures{};
        TEST_ASSERT_NOT_NULL(pub_c);
        cy_ack_timeout_set(pub_c, ACK_TIMEOUT, 0);
        const auto make_expected = [&](const std::uint64_t seqno, const std::uint8_t type, const std::uint64_t oldest) {
            const auto log_seqno = static_cast<unsigned char>(std::bit_width(seqno + 1U) - 1);
            const auto byte_2    = static_cast<unsigned char>((seqno >= (oldest + 256U)) ? 4U : 0U); // log-backlog
            header_t   out{ type, log_seqno, byte_2, 0xFFU };
            for (std::size_t i = 0U; i < 8U; i++) {
                out.at(8U + i)  = static_cast<unsigned char>((hash >> (i * 8U)) & 0xFFU);
                out.at(16U + i) = static_cast<unsigned char>(((baseline + seqno) >> (i * 8U)) & 0xFFU);
            }
            return out;
        };
        std::uint64_t oldest     = 1U; // The seqno of the oldest pending message.
        const auto    check_last = [&](const std::uint64_t seqno, const std::uint8_t type) {
            const header_t expected = make_expected(seqno, type, oldest);
            TEST_ASSERT_EQUAL_UINT8_ARRAY(expected.data(), headers.back().data(), header_bytes);
        };
        for (std::uint64_t seqno = 0U; seqno < 300U; seqno++) {
            if ((seqno % 3U) == 0U) {
                TEST_ASSERT_EQUAL_INT(CY_OK, cy_publish(pub_a, deadline, msg));
            } else {
                futures.push_back(((seqno % 3U) == 1U) ? cy_publish_reliable(pub_b, deadline, msg)
                                                       : cy_request(pub_c, deadline, ACK_TIMEOUT, msg));
                TEST_ASSERT_NOT_NULL(futures.back());
            }
            TEST_ASSERT_EQUAL_size_t(seqno + 1U, headers.size());
            check_last(seqno, ((seqno % 3U) == 0U) ? 0U : 1U);
        }

        // Multicast retransmissions.
        spin_to(platform, ACK_TIMEOUT);
        TEST_ASSERT_EQUAL_size_t(500U, headers.size());
        for (std::uint64_t seqno = 0U; seqno < 300U; seqno++) {
            const auto count = std::count(headers.begin() + 300, headers.end(), make_expected(seqno, 1U, oldest));
            TEST_ASSERT_EQUAL_INT64(((seqno % 3U) == 0U) ? 0 : 1, count);
        }

        // Unicast retransmission; the logarithm of the counter has grown in the meantime.
        dispatch_ack(&platform, baseline + 1U, hash, UINT64_C(0xACE), platform.now);
        oldest = 2U;
        futures.push_back(cy_publish_reliable(pub_a, platform.now + deadline, msg));
        TEST_ASSERT_NOT_NULL(futures.back());
        check_last(300U, 1U);
        for (std::uint64_t seqno = 301U; seqno < 600U; seqno++) {
            TEST_ASSERT_EQUAL_INT(CY_OK, cy_publish(pub_b, platform.now + deadline, msg));
            check_last(seqno, 0U);
        }
        const std::size_t unicast_count = platform.unicast_count;
        spin_to(platform, platform.now + ACK_TIMEOUT);
        TEST_ASSERT_EQUAL_size_t(unicast_count + 1U, platform.unicast_count);
        TEST_ASSERT_EQUAL_UINT8_ARRAY(
          make_expected(300U, 1U, oldest).data(), platform.last_unicast.data(), header_bytes);

        for (cy_future_t* const fut : futures) {
            cy_future_destroy(fut);
        }
        for (cy_publisher_t* const pub : { pub_a, pub_b, pub_c }) {
            cy_unadvertise(pub);
        }
        test_end(platform);
    }
}

// The bits of the log-timeout are split between two bytes; the lower six bits of the first one are the log-seqno.
void test_message_header_log_timeout_values()
{
    struct timeout_case_t final
    {
        cy_us_t                      remaining;
        std::array<unsigned char, 2> bytes;
    };
    static const std::array<timeout_case_t, 14> cases = { {
      { .remaining = 0, .bytes = { 0x00U, 0x00U } },
      { .remaining = 1, .bytes = { 0x00U, 0x00U } },
      { .remaining = 1'000'000, .bytes = { 0x00U, 0x00U } },
      { .remaining = 1'000'001, .bytes = { 0x40U, 0x00U } },
      { .remaining = 3'000'000, .bytes = { 0x40U, 0x00U } },
      { .remaining = 3'000'001, .bytes = { 0x80U, 0x00U } },
      { .remaining = 7'000'001, .bytes = { 0xC0U, 0x00U } },
      { .remaining = 15'000'000, .bytes = { 0xC0U, 0x00U } },
      { .remaining = 15'000'001, .bytes = { 0x00U, 0x01U } },
      { .remaining = 63'000'001, .bytes = { 0x80U, 0x01U } },
      { .remaining = 32'767'000'000, .bytes = { 0x80U, 0x03U } },
      { .remaining = 32'767'000'001, .bytes = { 0xC0U, 0x03U } },
      { .remaining = 65'535'000'001, .bytes = { 0xC0U, 0x03U } }, // Capped.
      { .remaining = INT64_MAX - 5'000'000, .bytes = { 0xC0U, 0x03U } },
    } };
    for (const timeout_case_t& c : cases) {
        test_platform_t platform{};
        test_begin(platform);
        platform.now              = 5'000'000;
        cy_publisher_t* const pub = setup_publisher(platform, "reliable/log_timeout_values");
        const cy_bytes_t      msg = { .size = 1U, .data = "\xCF", .next = nullptr };
        cy_future_t* const    fut = cy_publish_reliable(pub, platform.now + c.remaining, msg);
        TEST_ASSERT_NOT_NULL(fut);
        TEST_ASSERT_EQUAL_size_t(1U, platform.message_headers.size());
        TEST_ASSERT_EQUAL_UINT8_ARRAY(c.bytes.data(), &platform.message_headers.front().at(1), 2U);
        cy_future_destroy(fut);
        cy_unadvertise(pub);
        test_end(platform);
    }
}

// The latest deadline of all messages on the topic counts, even if they are no longer pending.
void test_message_header_log_timeout_covers_all_messages()
{
    constexpr std::uint32_t baseline = 1000U;
    test_platform_t         platform{};
    test_begin(platform);
    platform.now           = 5'000'000;
    platform.vtable.random = [](cy_platform_t*) -> std::uint64_t { return baseline; };

    static const char* const topic_name = "reliable/log_timeout";
    cy_publisher_t* const    pub_a      = setup_publisher(platform, topic_name);
    cy_publisher_t* const    pub_b      = setup_publisher(platform, topic_name);
    cy_publisher_t* const    client     = cy_advertise_client(platform.cy, cy_str(topic_name), 64U);
    cy_publisher_t* const    other      = setup_publisher(platform, "reliable/log_timeout_other");
    TEST_ASSERT_NOT_NULL(client);
    cy_ack_timeout_set(client, ACK_TIMEOUT, ACK_TIMEOUT); // Retransmit at a constant rate.
    const cy_bytes_t msg     = { .size = 1U, .data = "\xD0", .next = nullptr };
    std::size_t      checked = 0U;
    const auto       check   = [&](const std::uint8_t log_timeout) {
        TEST_ASSERT_TRUE(checked < platform.message_headers.size());
        for (; checked < platform.message_headers.size(); checked++) {
            const header_t&     header = platform.message_headers.at(checked);
            const std::uint32_t both   = header.at(1) | (static_cast<std::uint32_t>(header.at(2)) << 8U);
            const std::uint32_t seqno = (header.at(16) | (static_cast<std::uint32_t>(header.at(17)) << 8U)) - baseline;
            TEST_ASSERT_EQUAL_UINT32(std::bit_width(seqno + 1U) - 1, both & 63U);
            TEST_ASSERT_EQUAL_UINT32(log_timeout, both >> 6U);
        }
    };

    // Best-effort messages are not retransmitted, but they may have to wait before they are transmitted.
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_publish(pub_a, platform.now, msg));
    check(0U);
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_publish(pub_a, platform.now + 2'000'000, msg));
    check(1U);
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_publish(pub_b, platform.now, msg));
    check(1U);

    // The request has the latest deadline, so the other messages do not matter regardless of the order.
    cy_future_t* const early = cy_publish_reliable(pub_b, platform.now + 4'000'000, msg);
    check(2U);
    const cy_us_t       deadline = platform.now + 100'000'000;
    cy_future_t* const  request  = cy_request(client, deadline, ACK_TIMEOUT, msg);
    const std::uint64_t tag      = captured_tag(platform);
    check(6U);
    cy_future_t* const late = cy_publish_reliable(pub_a, platform.now + ACK_TIMEOUT, msg);
    check(6U);
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_publish(pub_b, platform.now, msg));
    check(6U);
    for (cy_future_t* const fut : { early, late, request }) {
        TEST_ASSERT_NOT_NULL(fut);
    }

    // The topics are independent.
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_publish(other, platform.now + 1'000'000'000, msg));
    check(9U);
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_publish(pub_b, platform.now, msg));
    check(6U);

    // The value decreases in the retransmissions. The first message is retransmitted as well despite its own deadline.
    const auto expected = [&]() {
        const cy_us_t seconds = std::max<cy_us_t>((deadline - platform.now + 999'999) / 1'000'000, 1);
        return static_cast<std::uint8_t>(std::bit_width(static_cast<std::uint64_t>(seconds)) - 1);
    };
    const std::size_t before = checked;
    spin_to(platform, platform.now + ACK_TIMEOUT);
    check(6U);
    TEST_ASSERT_EQUAL_size_t(before + 2U, checked);
    cy_future_destroy(early);
    cy_future_destroy(late);
    while (platform.now < (deadline - 50'000'000)) {
        spin_to(platform, platform.now + ACK_TIMEOUT);
        check(expected());
    }
    TEST_ASSERT_EQUAL_size_t(before + 501U, checked);
    TEST_ASSERT_EQUAL_UINT8(5U, expected());

    // The request is delivered and then destroyed, but its deadline still counts.
    dispatch_ack(&platform, tag, topic_hash_for(platform, topic_name), UINT64_C(0xACE), platform.now);
    for (const cy_us_t end : { deadline - 20'000'000, deadline + 2'000'000 }) {
        while (platform.now < end) {
            spin_to(platform, platform.now + ACK_TIMEOUT);
            TEST_ASSERT_EQUAL_INT(CY_OK, cy_publish(pub_b, platform.now, msg));
            TEST_ASSERT_EQUAL_size_t(checked + 1U, platform.message_headers.size());
            check(expected());
        }
        if (end < deadline) {
            cy_future_destroy(request);
        }
    }
    TEST_ASSERT_EQUAL_UINT8(0U, expected());

    for (cy_publisher_t* const pub : { pub_a, pub_b, client, other }) {
        cy_unadvertise(pub);
    }
    test_end(platform);
}

// The distance to the oldest message that may still be retransmitted, regardless of the publisher.
void test_message_header_log_backlog()
{
    enum class outcome_t : std::uint8_t
    {
        acknowledged,
        expired,
        destroyed,
    };
    for (const outcome_t outcome : { outcome_t::acknowledged, outcome_t::expired, outcome_t::destroyed }) {
        for (const bool request_first : { false, true }) {
            test_platform_t platform{};
            test_begin(platform);

            static const char* const topic_name = "reliable/log_backlog";
            cy_publisher_t* const    pub_a      = setup_publisher(platform, topic_name);
            cy_publisher_t* const    pub_b      = setup_publisher(platform, topic_name);
            cy_publisher_t* const    client     = cy_advertise_client(platform.cy, cy_str(topic_name), 64U);
            cy_publisher_t* const    other      = setup_publisher(platform, "reliable/log_backlog_other");
            TEST_ASSERT_NOT_NULL(client);
            for (cy_publisher_t* const pub : { pub_a, client }) {
                cy_ack_timeout_set(pub, ACK_TIMEOUT, ACK_TIMEOUT); // Retransmit at a constant rate.
            }
            const std::uint64_t hash    = topic_hash_for(platform, topic_name);
            const cy_bytes_t    msg     = { .size = 1U, .data = "\xD1", .next = nullptr };
            const auto&         headers = platform.message_headers;

            // The deadlines are too short to affect the log-timeout, which shares the byte with the log-backlog.
            const auto check_last = [&](const std::uint8_t log_backlog) {
                TEST_ASSERT_EQUAL_UINT8(log_backlog << 2U, headers.back().at(2));
            };
            const auto publish_best_effort = [&](const std::size_t count, const std::uint8_t last_log_backlog) {
                for (std::size_t i = 0U; i < count; i++) {
                    TEST_ASSERT_EQUAL_INT(CY_OK, cy_publish(((i % 2U) == 0U) ? pub_b : client, platform.now, msg));
                }
                check_last(last_log_backlog);
                TEST_ASSERT_EQUAL_INT(CY_OK, cy_publish(other, platform.now, msg));
                check_last(0U); // The topics are independent.
            };
            const auto publish_reliable = [&](const bool request, const cy_us_t deadline) {
                cy_future_t* const out = request ? cy_request(client, deadline, ACK_TIMEOUT, msg) //
                                                 : cy_publish_reliable(pub_a, deadline, msg);
                TEST_ASSERT_NOT_NULL(out);
                return out;
            };
            const auto finish = [&](cy_future_t* const future, const std::uint64_t tag, const cy_us_t deadline) {
                if (outcome == outcome_t::acknowledged) {
                    dispatch_ack(&platform, tag, hash, UINT64_C(0xACE), platform.now);
                } else if (outcome == outcome_t::expired) {
                    spin_to(platform, deadline);
                } else {
                    cy_future_destroy(future);
                }
            };

            publish_best_effort(300U, 0U);
            const cy_us_t       old_deadline = 4 * ACK_TIMEOUT;
            cy_future_t* const  old_future   = publish_reliable(request_first, old_deadline);
            const std::uint64_t old_tag      = captured_tag(platform);
            check_last(0U);
            publish_best_effort(255U, 0U);
            publish_best_effort(1U, 1U);
            const cy_us_t       new_deadline = 9 * ACK_TIMEOUT;
            cy_future_t* const  new_future   = publish_reliable(!request_first, new_deadline);
            const std::uint64_t new_tag      = captured_tag(platform);
            check_last(1U);
            publish_best_effort(1000U, 2U);

            // The oldest message does not count itself when it is retransmitted.
            const std::size_t before = headers.size();
            spin_to(platform, ACK_TIMEOUT);
            TEST_ASSERT_EQUAL_size_t(before + 2U, headers.size());
            for (std::size_t i = before; i < headers.size(); i++) {
                const bool is_old = headers.at(i).at(16) == (old_tag & 0xFFU);
                TEST_ASSERT_EQUAL_UINT8(is_old ? 0x00U : 0x04U, headers.at(i).at(2));
                TEST_ASSERT_EQUAL_UINT8((is_old ? old_tag : new_tag) & 0xFFU, headers.at(i).at(16));
            }
            TEST_ASSERT_NOT_EQUAL_UINT8(headers.at(before).at(16), headers.at(before + 1U).at(16));

            // The other one becomes the oldest, so the value also decreases in its retransmissions.
            finish(old_future, old_tag, old_deadline);
            publish_best_effort(1U, 1U);
            const std::size_t after = headers.size();
            spin_to(platform, platform.now + ACK_TIMEOUT);
            TEST_ASSERT_EQUAL_size_t(after + 1U, headers.size());
            TEST_ASSERT_EQUAL_UINT8(new_tag & 0xFFU, headers.back().at(16));
            check_last(0U);
            finish(new_future, new_tag, new_deadline);
            publish_best_effort(1U, 0U);

            if (outcome != outcome_t::destroyed) {
                cy_future_destroy(old_future);
                cy_future_destroy(new_future);
            }
            for (cy_publisher_t* const pub : { pub_a, pub_b, client, other }) {
                cy_unadvertise(pub);
            }
            test_end(platform);
        }
    }
}

} // namespace

extern "C" void setUp()
{
    TEST_ASSERT_EQUAL_size_t(0, cy_test_message_live_count());
    cy_test_message_reset_counters();
}

extern "C" void tearDown() { TEST_ASSERT_EQUAL_size_t(0, cy_test_message_live_count()); }

int main()
{
    UNITY_BEGIN();
    RUN_TEST(test_null_publisher);
    RUN_TEST(test_negative_deadline);
    RUN_TEST(test_null_data_nonzero_size);
    RUN_TEST(test_no_subscribers_single_ack_succeeds);
    RUN_TEST(test_no_subscribers_timeout_fails);
    RUN_TEST(test_no_subscribers_timeout_with_prior_ack_succeeds);
    RUN_TEST(test_one_subscriber_acked);
    RUN_TEST(test_two_subscribers_both_acked);
    RUN_TEST(test_two_subscribers_one_acks);
    RUN_TEST(test_two_subscribers_none_ack_timeout);
    RUN_TEST(test_retransmission_on_timeout);
    RUN_TEST(test_initial_send_failure_returns_null);
    RUN_TEST(test_single_remaining_retry_switches_to_unicast);
    RUN_TEST(test_retransmission_send_error_does_not_abort_future);
    RUN_TEST(test_retransmission_send_error_partial_known_acks_fails);
    RUN_TEST(test_retransmission_send_error_all_known_acks_succeeds);
    RUN_TEST(test_retransmission_send_error_no_associations_single_ack_succeeds);
    RUN_TEST(test_retransmission_send_error_is_sticky_across_retries);
    RUN_TEST(test_exponential_backoff_second_timeout);
    RUN_TEST(test_last_attempt_no_further_retransmission);
    RUN_TEST(test_unicast_retry_single_remaining);
    RUN_TEST(test_tight_deadline_no_retransmission);
    RUN_TEST(test_tight_deadline_ack_succeeds);
    RUN_TEST(test_scheduler_lag_at_deadline_no_retransmission);
    RUN_TEST(test_scheduler_lag_past_deadline_no_retransmission);
    RUN_TEST(test_scheduler_lag_near_deadline_clamps_multicast_retry_deadline);
    RUN_TEST(test_scheduler_lag_near_deadline_no_associations_ack_still_succeeds);
    RUN_TEST(test_scheduler_lag_near_deadline_single_remaining_uses_unicast_and_clamps_deadline);
    RUN_TEST(test_scheduler_lag_near_deadline_single_remaining_ack_after_lag_succeeds);
    RUN_TEST(test_future_destroy_pending_cancels);
    RUN_TEST(test_future_callback_on_success);
    RUN_TEST(test_future_callback_on_timeout);
    RUN_TEST(test_future_callback_set_after_completion);
    RUN_TEST(test_future_auto_destroy_callback);
    RUN_TEST(test_future_context_set_get);
    RUN_TEST(test_future_status_success_after_ack);
    RUN_TEST(test_multiple_concurrent_futures);
    RUN_TEST(test_ack_builds_association);
    RUN_TEST(test_ack_from_unknown_remote_still_succeeds);
    RUN_TEST(test_ack_oom_still_succeeds);
    RUN_TEST(test_duplicate_ack_from_same_remote);
    RUN_TEST(test_duplicate_ack_while_pending);
    RUN_TEST(test_ack_future_seqno_ignored);
    RUN_TEST(test_ack_invalid_seqno_ignored);
    RUN_TEST(test_ack_incompatibility_rejected);
    RUN_TEST(test_ack_orphan_topic_hash_is_ignored);
    RUN_TEST(test_send_message_ack_error_path);
    RUN_TEST(test_oom_future_alloc);
    RUN_TEST(test_oom_bitmap_alloc);
    RUN_TEST(test_oom_bytes_dup);
    RUN_TEST(test_empty_message);
    RUN_TEST(test_association_eviction_on_slack);
    RUN_TEST(test_association_at_slack_limit_is_skipped);
    RUN_TEST(test_nack_from_unassociated_remote);
    RUN_TEST(test_response_ack_unicast_failure);
    RUN_TEST(test_message_header_layout);
    RUN_TEST(test_message_header_log_timeout_values);
    RUN_TEST(test_message_header_log_timeout_covers_all_messages);
    RUN_TEST(test_message_header_log_backlog);
    return UNITY_END();
}
