#include <cy_platform.h>
#include <rapidhash.h>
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
#include <vector>

namespace {
constexpr std::uint8_t header_msg_best_effort = 0U;
constexpr std::uint8_t header_msg_reliable    = 1U;
constexpr std::uint8_t header_msg_ack         = 2U;
constexpr std::uint8_t header_msg_nack        = 3U;
constexpr std::size_t  header_bytes           = 24U;
constexpr std::int8_t  lage_max               = 35;

struct arrival_capture_t
{
    std::size_t                   count{ 0U };
    std::array<std::uint64_t, 16> tags{};
    std::array<unsigned char, 16> first_payload_byte{};
};

struct self_unsub_capture_t
{
    std::size_t count{ 0U };
};

struct test_platform_t final : api_test::test_platform_base_t
{
    std::size_t                   unicast_count{ 0U };
    std::array<unsigned char, 16> last_unicast{};
    cy_us_t                       last_unicast_deadline{ 0 };
    std::size_t                   unicast_extent{ 0U };
    cy_diag_t                     diag{};

    std::size_t fail_after_n_allocs{ SIZE_MAX };
    std::size_t alloc_counter{ 0U };
    std::size_t max_fragments{ SIZE_MAX }; ///< The heap is full if there are this many.
    std::size_t async_error_count{ 0U };
    bool        expect_async_errors{ false };
};

test_platform_t* platform_from(cy_platform_t* const platform)
{
    return api_test::platform_from<test_platform_t>(platform);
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
    (void)platform;
    (void)writer;
    (void)deadline;
    (void)priority;
    (void)message;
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
        const std::size_t to_copy =
          ((self->last_unicast.size() - copied) < frag->size) ? (self->last_unicast.size() - copied) : frag->size;
        std::memcpy(self->last_unicast.data() + copied, frag->data, to_copy);
        copied += to_copy;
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

extern "C" cy_us_t platform_now(cy_platform_t* const platform) { return platform_from(platform)->now; }

extern "C" void* platform_realloc(cy_platform_t* const platform, void* const ptr, const std::size_t size)
{
    test_platform_t* const self = platform_from(platform);
    if ((ptr == nullptr) && (size > 0U)) {
        if ((self->alloc_counter >= self->fail_after_n_allocs) ||
            (guarded_heap_allocated_fragments(&self->core_heap) >= self->max_fragments)) {
            return nullptr;
        }
        self->alloc_counter++;
    }
    return api_test::core_heap_realloc<test_platform_t>(platform, ptr, size);
}

extern "C" std::uint64_t platform_random(cy_platform_t* const platform)
{
    return api_test::random_lcg<test_platform_t>(platform);
}

test_platform_t* platform_from_diag(cy_diag_t* const diag)
{
    TEST_ASSERT_NOT_NULL(diag);
    auto* const out = static_cast<test_platform_t*>(diag->user_context.ptr[0]);
    TEST_ASSERT_NOT_NULL(out);
    return out;
}

extern "C" void platform_diag_async_error(cy_diag_t* const    diag,
                                          cy_topic_t* const   topic,
                                          const cy_err_t      error,
                                          const std::uint16_t line_number)
{
    (void)topic;
    (void)error;
    (void)line_number;
    test_platform_t* const self = platform_from_diag(diag);
    self->async_error_count++;
    if (!self->expect_async_errors) {
        TEST_FAIL_MESSAGE("Unexpected async error callback invocation");
    }
}

const cy_diag_vtable_t platform_diag_vtable = {
    .async_error       = platform_diag_async_error,
    .topic_created     = nullptr,
    .topic_destroyed   = nullptr,
    .topic_reallocated = nullptr,
    .gossip_processed  = nullptr,
};

extern "C" void on_arrival_capture_rx(cy_future_t* const sub)
{
    const cy_arrival_t arrival = cy_arrival_move(sub);
    if (arrival.message.content == nullptr) {
        return;
    }

    arrival_capture_t* const cap = static_cast<arrival_capture_t*>(cy_future_context(sub).ptr[0]);
    TEST_ASSERT_NOT_NULL(cap);
    TEST_ASSERT(cap->count < cap->tags.size());
    const std::size_t idx = cap->count++;
    cap->tags.at(idx)     = arrival.breadcrumb.message_tag;

    unsigned char first = 0xFFU;
    if (cy_message_read(arrival.message.content, 0U, 1U, &first) == 0U) {
        first = 0xFFU;
    }
    cap->first_payload_byte.at(idx) = first;
    cy_message_refcount_dec(arrival.message.content);
}

extern "C" void on_arrival_self_unsub(cy_future_t* const sub)
{
    const cy_arrival_t arrival = cy_arrival_move(sub);
    if (arrival.message.content == nullptr) {
        return;
    }

    self_unsub_capture_t* const cap = static_cast<self_unsub_capture_t*>(cy_future_context(sub).ptr[0]);
    TEST_ASSERT_NOT_NULL(cap);
    cap->count++;
    cy_message_refcount_dec(arrival.message.content);
    cy_future_destroy(sub);
}

extern "C" void on_arrival_count_only(cy_future_t* const sub)
{
    const cy_arrival_t arrival = cy_arrival_move(sub);
    if (arrival.message.content == nullptr) {
        return;
    }

    self_unsub_capture_t* const cap = static_cast<self_unsub_capture_t*>(cy_future_context(sub).ptr[0]);
    TEST_ASSERT_NOT_NULL(cap);
    cap->count++;
    cy_message_refcount_dec(arrival.message.content);
}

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

void assert_message_counters(const std::size_t destroyed, const std::size_t live)
{
    TEST_ASSERT_EQUAL_size_t(destroyed, cy_test_message_destroy_count());
    TEST_ASSERT_EQUAL_size_t(live, cy_test_message_live_count());
}

void dispatch_message(test_platform_t* const  self,
                      const cy_topic_t* const topic,
                      const std::uint8_t      type,
                      const std::uint64_t     tag,
                      const std::uint64_t     remote_id,
                      const cy_us_t           timestamp,
                      const unsigned char     payload_byte)
{
    std::array<unsigned char, header_bytes + 1U> wire{};
    make_message_header(wire.data(), type, tag, cy_topic_hash(topic));
    wire[header_bytes]       = payload_byte;
    const cy_lane_t     lane = { .id = remote_id, .ctx = { { 0 } }, .prio = cy_prio_nominal };
    cy_message_t* const msg  = cy_test_message_make(&self->message_heap, wire.data(), wire.size());
    TEST_ASSERT_NOT_NULL(msg);

    cy_message_ts_t message{};
    message.timestamp = timestamp;
    message.content   = msg;
    cy_on_message(&self->platform, lane, nullptr, message);
}

void dispatch_raw(test_platform_t* const     self,
                  const unsigned char* const wire,
                  const std::size_t          wire_size,
                  const cy_lane_t            lane,
                  const cy_subject_reader_t* reader,
                  const cy_us_t              timestamp)
{
    cy_message_t* const msg = cy_test_message_make(&self->message_heap, wire, wire_size);
    TEST_ASSERT_NOT_NULL(msg);

    cy_message_ts_t message{};
    message.timestamp                     = timestamp;
    message.content                       = msg;
    const std::uint32_t* const subject_id = (reader != nullptr) ? &reader->subject_id : nullptr;
    cy_on_message(&self->platform, lane, subject_id, message);
}

std::uint32_t compute_subject_id(const std::uint64_t hash, const std::uint32_t evictions, const std::uint32_t modulus)
{
    const std::uint64_t h      = hash % modulus;
    const std::uint64_t e      = static_cast<std::uint64_t>(evictions) % modulus;
    const std::uint64_t offset = (h + ((e * e) % modulus)) % modulus;
    return CY_SUBJECT_ID_PINNED_MAX + 1U + static_cast<std::uint32_t>(offset);
}

void test_api_malformed_header_drops_message()
{
    test_platform_t platform{};
    platform_init(&platform);

    const std::array<unsigned char, 3> wire = { 0x01U, 0x02U, 0x03U };
    cy_message_t* const                msg  = cy_test_message_make(&platform.message_heap, wire.data(), wire.size());
    TEST_ASSERT_NOT_NULL(msg);

    cy_message_ts_t mts{};
    mts.timestamp        = 10;
    mts.content          = msg;
    const cy_lane_t lane = { .id = 1234U, .ctx = { { 0 } }, .prio = cy_prio_nominal };

    cy_on_message(&platform.platform, lane, nullptr, mts);
    TEST_ASSERT_EQUAL_size_t(1, cy_test_message_destroy_count());
    TEST_ASSERT_EQUAL_size_t(0, cy_test_message_live_count());
    TEST_ASSERT_EQUAL_size_t(0, platform.unicast_count);

    platform_deinit(&platform);
}

// The reserved bits are the three most significant bits of byte 2.
void check_reserved_bits_are_ignored(const bool multicast)
{
    test_platform_t platform{};
    platform_init(&platform);
    cy_test_message_reset_counters();

    cy_future_t* const sub = cy_subscribe(platform.cy, cy_str("rx/reserved"), 256U);
    TEST_ASSERT_NOT_NULL(sub);
    const cy_topic_t* const topic = cy_topic_find_by_name(platform.cy, cy_str("rx/reserved"));
    TEST_ASSERT_NOT_NULL(topic);
    const std::uint64_t       hash   = cy_topic_hash(topic);
    const cy_subject_reader_t reader = { .subject_id =
                                           compute_subject_id(hash, 0U, platform.platform.subject_id_modulus),
                                         .extent = 0 };
    const cy_lane_t           lane   = { .id = UINT64_C(0x901), .ctx = { { 0 } }, .prio = cy_prio_nominal };

    std::uint64_t tag  = 0U;
    std::size_t   acks = 0U;
    for (const std::uint8_t type : { header_msg_best_effort, header_msg_reliable }) {
        for (std::uint32_t i = 5U; i <= 8U; i++) { // Each bit alone and then all of them.
            const std::uint32_t                          reserved = (i < 8U) ? (1U << i) : 0xE0U;
            std::array<unsigned char, header_bytes + 1U> wire{};
            make_message_header(wire.data(), type, ++tag, hash);
            wire[2] = static_cast<unsigned char>(wire[2] | reserved);
            dispatch_raw(&platform, wire.data(), wire.size(), lane, multicast ? &reader : nullptr, 200);
            acks += (type == header_msg_reliable) ? 1U : 0U;
            TEST_ASSERT_EQUAL_UINT64(tag, cy_arrival_count(sub));
            TEST_ASSERT_EQUAL_UINT64(tag, cy_arrival_borrow(sub).breadcrumb.message_tag);
            TEST_ASSERT_EQUAL_size_t(acks, platform.unicast_count);
        }
    }

    cy_future_destroy(sub);
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    platform_deinit(&platform);
}

void test_api_inline_msg_ignores_reserved_bits() { check_reserved_bits_are_ignored(false); }

void test_api_inline_msg_rejects_invalid_lage()
{
    test_platform_t platform{};
    platform_init(&platform);
    cy_test_message_reset_counters();

    self_unsub_capture_t capture{};
    cy_future_t* const   sub = cy_subscribe(platform.cy, cy_str("rx/inline/lage"), 256U);
    TEST_ASSERT_NOT_NULL(sub);
    cy_user_context_t context = CY_USER_CONTEXT_EMPTY;
    context.ptr[0]            = &capture;
    cy_future_context_set(sub, context);
    cy_future_callback_set(sub, on_arrival_count_only);

    const cy_topic_t* const topic = cy_topic_find_by_name(platform.cy, cy_str("rx/inline/lage"));
    TEST_ASSERT_NOT_NULL(topic);
    std::array<unsigned char, header_bytes + 1U> wire{};
    make_message_header(wire.data(), header_msg_best_effort, UINT64_C(106), cy_topic_hash(topic));
    wire[3]              = static_cast<unsigned char>(127); // invalid lage (> LAGE_MAX)
    wire[header_bytes]   = 0x66U;
    const cy_lane_t lane = { .id = UINT64_C(0x906), .ctx = { { 0 } }, .prio = cy_prio_nominal };

    dispatch_raw(&platform, wire.data(), wire.size(), lane, nullptr, 205);
    TEST_ASSERT_EQUAL_size_t(0U, capture.count);
    TEST_ASSERT_EQUAL_size_t(0U, platform.unicast_count);

    cy_future_destroy(sub);
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    platform_deinit(&platform);
}

void test_api_inline_msg_accepts_pinned_evictions_with_in_range_lage()
{
    test_platform_t platform{};
    platform_init(&platform);
    cy_test_message_reset_counters();

    arrival_capture_t  capture{};
    cy_future_t* const sub = cy_subscribe(platform.cy, cy_str("v1#5"), 256U);
    TEST_ASSERT_NOT_NULL(sub);
    cy_user_context_t context = CY_USER_CONTEXT_EMPTY;
    context.ptr[0]            = &capture;
    cy_future_context_set(sub, context);
    cy_future_callback_set(sub, on_arrival_capture_rx);

    const cy_topic_t* const topic = cy_topic_find_by_name(platform.cy, cy_str("v1"));
    TEST_ASSERT_NOT_NULL(topic);
    TEST_ASSERT_EQUAL_UINT64(rapidhash("v1", 2U), cy_topic_hash(topic)); // Pin stripped; name is "v1".
    const cy_subject_reader_t reader = { .subject_id = 5U, .extent = 0 };

    const auto                              pinned_ev      = static_cast<std::uint32_t>(UINT32_MAX - 5U);
    static const std::array<std::int8_t, 4> accepted_lages = { -1, 0, 5, lage_max };
    const cy_lane_t                         lane = { .id = UINT64_C(0x902), .ctx = { { 0 } }, .prio = cy_prio_nominal };

    for (std::size_t i = 0; i < accepted_lages.size(); i++) {
        std::array<unsigned char, header_bytes + 1U> wire{};
        make_message_header(wire.data(), header_msg_best_effort, UINT64_C(102) + i, cy_topic_hash(topic));
        wire[3]            = static_cast<unsigned char>(accepted_lages.at(i));
        wire[4]            = static_cast<unsigned char>(pinned_ev >> 0U);
        wire[5]            = static_cast<unsigned char>(pinned_ev >> 8U);
        wire[6]            = static_cast<unsigned char>(pinned_ev >> 16U);
        wire[7]            = static_cast<unsigned char>(pinned_ev >> 24U);
        wire[header_bytes] = static_cast<unsigned char>(0x22U + i);

        dispatch_raw(
          &platform, wire.data(), wire.size(), lane, &reader, static_cast<cy_us_t>(201) + static_cast<cy_us_t>(i));
        TEST_ASSERT_EQUAL_size_t(i + 1U, capture.count);
        TEST_ASSERT_EQUAL_UINT64(UINT64_C(102) + i, capture.tags.at(i));
        TEST_ASSERT_EQUAL_UINT8(static_cast<unsigned char>(0x22U + i), capture.first_payload_byte.at(i));
    }

    TEST_ASSERT_EQUAL_size_t(0U, platform.unicast_count);

    cy_future_destroy(sub);
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    platform_deinit(&platform);
}

void test_api_inline_msg_rejects_multicast_subject_mismatch()
{
    test_platform_t platform{};
    platform_init(&platform);
    cy_test_message_reset_counters();

    self_unsub_capture_t capture{};
    cy_future_t* const   sub = cy_subscribe(platform.cy, cy_str("rx/inline/mismatch"), 256U);
    TEST_ASSERT_NOT_NULL(sub);
    cy_user_context_t context = CY_USER_CONTEXT_EMPTY;
    context.ptr[0]            = &capture;
    cy_future_context_set(sub, context);
    cy_future_callback_set(sub, on_arrival_count_only);

    const cy_topic_t* const topic = cy_topic_find_by_name(platform.cy, cy_str("rx/inline/mismatch"));
    TEST_ASSERT_NOT_NULL(topic);
    const std::uint64_t       hash     = cy_topic_hash(topic);
    const std::uint32_t       modulus  = platform.platform.subject_id_modulus;
    const std::uint32_t       expected = compute_subject_id(hash, 0U, modulus);
    const std::uint32_t       max_sid  = CY_SUBJECT_ID_MAX(modulus);
    const std::uint32_t       mismatch = (expected < max_sid) ? (expected + 1U) : (expected - 1U);
    const cy_subject_reader_t reader   = { .subject_id = mismatch, .extent = 0 };

    std::array<unsigned char, header_bytes + 1U> wire{};
    make_message_header(wire.data(), header_msg_best_effort, UINT64_C(103), hash);
    wire[header_bytes]   = 0x33U;
    const cy_lane_t lane = { .id = UINT64_C(0x903), .ctx = { { 0 } }, .prio = cy_prio_nominal };

    dispatch_raw(&platform, wire.data(), wire.size(), lane, &reader, 202);
    TEST_ASSERT_EQUAL_size_t(0U, capture.count);
    TEST_ASSERT_EQUAL_size_t(0U, platform.unicast_count);

    cy_future_destroy(sub);
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    platform_deinit(&platform);
}

void test_api_inline_msg_unicast_skips_subject_consistency_check()
{
    test_platform_t platform{};
    platform_init(&platform);
    cy_test_message_reset_counters();

    arrival_capture_t  capture{};
    cy_future_t* const sub = cy_subscribe(platform.cy, cy_str("rx/inline/unicast/consistency"), 256U);
    TEST_ASSERT_NOT_NULL(sub);
    cy_user_context_t context = CY_USER_CONTEXT_EMPTY;
    context.ptr[0]            = &capture;
    cy_future_context_set(sub, context);
    cy_future_callback_set(sub, on_arrival_capture_rx);

    const cy_topic_t* const topic = cy_topic_find_by_name(platform.cy, cy_str("rx/inline/unicast/consistency"));
    TEST_ASSERT_NOT_NULL(topic);
    std::array<unsigned char, header_bytes + 1U> wire{};
    make_message_header(wire.data(), header_msg_best_effort, UINT64_C(104), cy_topic_hash(topic));
    wire[4]              = 1U; // mismatched evictions would alter multicast subject mapping
    wire[header_bytes]   = 0x44U;
    const cy_lane_t lane = { .id = UINT64_C(0x904), .ctx = { { 0 } }, .prio = cy_prio_nominal };

    dispatch_raw(&platform, wire.data(), wire.size(), lane, nullptr, 203);
    TEST_ASSERT_EQUAL_size_t(1U, capture.count);
    TEST_ASSERT_EQUAL_UINT64(UINT64_C(104), capture.tags[0]);
    TEST_ASSERT_EQUAL_size_t(0U, platform.unicast_count);

    cy_future_destroy(sub);
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    platform_deinit(&platform);
}

void test_api_inline_msg_unknown_topic_collision_path_smoke()
{
    test_platform_t platform{};
    platform_init(&platform);
    cy_test_message_reset_counters();

    self_unsub_capture_t capture{};
    cy_future_t* const   sub = cy_subscribe(platform.cy, cy_str("rx/inline/collision/local"), 256U);
    TEST_ASSERT_NOT_NULL(sub);
    cy_user_context_t context = CY_USER_CONTEXT_EMPTY;
    context.ptr[0]            = &capture;
    cy_future_context_set(sub, context);
    cy_future_callback_set(sub, on_arrival_count_only);

    const cy_topic_t* const local_topic = cy_topic_find_by_name(platform.cy, cy_str("rx/inline/collision/local"));
    TEST_ASSERT_NOT_NULL(local_topic);
    const std::uint32_t modulus     = platform.platform.subject_id_modulus;
    const std::uint64_t remote_hash = cy_topic_hash(local_topic) + static_cast<std::uint64_t>(modulus);
    TEST_ASSERT_NULL(cy_topic_find_by_hash(platform.cy, remote_hash));
    const cy_subject_reader_t reader = { .subject_id = compute_subject_id(remote_hash, 0U, modulus), .extent = 0 };

    std::array<unsigned char, header_bytes + 1U> wire{};
    make_message_header(wire.data(), header_msg_best_effort, UINT64_C(105), remote_hash);
    wire[header_bytes]   = 0x55U;
    const cy_lane_t lane = { .id = UINT64_C(0x905), .ctx = { { 0 } }, .prio = cy_prio_nominal };

    dispatch_raw(&platform, wire.data(), wire.size(), lane, &reader, 204);
    TEST_ASSERT_EQUAL_size_t(0U, capture.count);
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_once(platform.cy));

    cy_future_destroy(sub);
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    platform_deinit(&platform);
}

void test_api_reliable_duplicate_acked_once_to_application()
{
    test_platform_t platform{};
    platform_init(&platform);
    cy_test_message_reset_counters();

    arrival_capture_t  capture{};
    cy_future_t* const sub = cy_subscribe(platform.cy, cy_str("rx/dup"), 256U);
    TEST_ASSERT_NOT_NULL(sub);

    cy_user_context_t context = CY_USER_CONTEXT_EMPTY;
    context.ptr[0]            = &capture;
    cy_future_context_set(sub, context);
    cy_future_callback_set(sub, on_arrival_capture_rx);

    const cy_topic_t* const topic = cy_topic_find_by_name(platform.cy, cy_str("rx/dup"));
    TEST_ASSERT_NOT_NULL(topic);

    dispatch_message(&platform, topic, header_msg_reliable, 0x1234U, 0xAAU, 100, 0x11U);
    dispatch_message(&platform, topic, header_msg_reliable, 0x1234U, 0xAAU, 101, 0x22U);

    TEST_ASSERT_EQUAL_size_t(1, capture.count);
    TEST_ASSERT_EQUAL_UINT64(0x1234U, capture.tags[0]);
    TEST_ASSERT_EQUAL_size_t(2, platform.unicast_count);
    TEST_ASSERT_EQUAL_UINT8(header_msg_ack, static_cast<std::uint8_t>(platform.last_unicast[0] & 63U));
    TEST_ASSERT_EQUAL_size_t(0, cy_test_message_live_count());

    cy_future_destroy(sub);
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));

    platform_deinit(&platform);
}

// The timestamp is that of the first frame, so it may be far in the past if the message is long and the link is slow.
void test_api_reliable_slow_message_is_acked_in_time()
{
    test_platform_t platform{};
    platform_init(&platform);
    cy_test_message_reset_counters();

    cy_future_t* const sub = cy_subscribe(platform.cy, cy_str("rx/slow"), 256U);
    TEST_ASSERT_NOT_NULL(sub);
    const cy_topic_t* const topic = cy_topic_find_by_name(platform.cy, cy_str("rx/slow"));
    TEST_ASSERT_NOT_NULL(topic);

    platform.now = 100'000'000;
    for (const cy_us_t timeout : { 30'000'000, 50'000'000 }) { // The second one is a duplicate.
        const std::size_t before = platform.unicast_count;
        cy_ack_timeout_default_set(platform.cy, 0, timeout);
        dispatch_message(&platform, topic, header_msg_reliable, 0x1234U, 0xAAU, platform.now - 20'000'000, 0x11U);
        TEST_ASSERT_EQUAL_size_t(before + 1U, platform.unicast_count);
        TEST_ASSERT_EQUAL_UINT8(header_msg_ack, static_cast<std::uint8_t>(platform.last_unicast[0] & 63U));
        TEST_ASSERT_EQUAL_INT64(platform.now + timeout, platform.last_unicast_deadline);
    }
    TEST_ASSERT_EQUAL_UINT64(1U, cy_arrival_count(sub));

    cy_future_destroy(sub);
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    platform_deinit(&platform);
}

void test_api_ordered_subscriber_timeout_flush()
{
    test_platform_t platform{};
    platform_init(&platform);
    cy_test_message_reset_counters();

    arrival_capture_t  capture{};
    cy_future_t* const sub = cy_subscribe_ordered(platform.cy, cy_str("rx/ord"), 256U, 10);
    TEST_ASSERT_NOT_NULL(sub);

    cy_user_context_t context = CY_USER_CONTEXT_EMPTY;
    context.ptr[0]            = &capture;
    cy_future_context_set(sub, context);
    cy_future_callback_set(sub, on_arrival_capture_rx);

    const cy_topic_t* const topic = cy_topic_find_by_name(platform.cy, cy_str("rx/ord"));
    TEST_ASSERT_NOT_NULL(topic);

    dispatch_message(&platform, topic, header_msg_best_effort, 8U, 0xBBU, 100, 0x41U);
    dispatch_message(&platform, topic, header_msg_best_effort, 9U, 0xBBU, 101, 0x42U);
    TEST_ASSERT_EQUAL_size_t(0, capture.count);
    TEST_ASSERT_EQUAL_size_t(0, platform.unicast_count);

    platform.now = 1000;
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    TEST_ASSERT_EQUAL_size_t(2, capture.count);
    TEST_ASSERT_EQUAL_UINT64(8U, capture.tags[0]);
    TEST_ASSERT_EQUAL_UINT64(9U, capture.tags[1]);
    TEST_ASSERT_EQUAL_size_t(0, cy_test_message_live_count());

    cy_future_destroy(sub);
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));

    platform_deinit(&platform);
}

void test_api_unsubscribe_from_own_callback_is_deferred_and_safe()
{
    test_platform_t platform{};
    platform_init(&platform);
    cy_test_message_reset_counters();

    self_unsub_capture_t capture{};
    cy_future_t* const   sub = cy_subscribe(platform.cy, cy_str("rx/unsub/self"), 256U);
    TEST_ASSERT_NOT_NULL(sub);

    cy_user_context_t context = CY_USER_CONTEXT_EMPTY;
    context.ptr[0]            = &capture;
    cy_future_context_set(sub, context);
    cy_future_callback_set(sub, on_arrival_self_unsub);

    const cy_topic_t* const topic = cy_topic_find_by_name(platform.cy, cy_str("rx/unsub/self"));
    TEST_ASSERT_NOT_NULL(topic);

    dispatch_message(&platform, topic, header_msg_best_effort, 100U, 0xA1U, 100, 0x11U);
    TEST_ASSERT_EQUAL_size_t(1U, capture.count);

    // Deferred destruction executes from the event loop.
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));

    // After deferred destruction, the callback shall no longer be invoked.
    dispatch_message(&platform, topic, header_msg_best_effort, 101U, 0xA1U, 101, 0x22U);
    TEST_ASSERT_EQUAL_size_t(1U, capture.count);
    TEST_ASSERT_EQUAL_size_t(0U, cy_test_message_live_count());

    platform_deinit(&platform);
}

void test_api_unsubscribe_effect_is_applied_on_spin()
{
    test_platform_t platform{};
    platform_init(&platform);
    cy_test_message_reset_counters();

    self_unsub_capture_t capture{};
    cy_future_t* const   sub = cy_subscribe(platform.cy, cy_str("rx/unsub/deferred"), 256U);
    TEST_ASSERT_NOT_NULL(sub);

    cy_user_context_t context = CY_USER_CONTEXT_EMPTY;
    context.ptr[0]            = &capture;
    cy_future_context_set(sub, context);
    cy_future_callback_set(sub, on_arrival_count_only);

    const cy_topic_t* const topic = cy_topic_find_by_name(platform.cy, cy_str("rx/unsub/deferred"));
    TEST_ASSERT_NOT_NULL(topic);

    cy_future_destroy(sub);

    // Destruction is deferred, but callbacks are disabled immediately.
    dispatch_message(&platform, topic, header_msg_best_effort, 200U, 0xA2U, 100, 0x31U);
    TEST_ASSERT_EQUAL_size_t(0U, capture.count);

    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));

    dispatch_message(&platform, topic, header_msg_best_effort, 201U, 0xA2U, 101, 0x32U);
    TEST_ASSERT_EQUAL_size_t(0U, capture.count);
    TEST_ASSERT_EQUAL_size_t(0U, cy_test_message_live_count());

    platform_deinit(&platform);
}

void test_api_subscriber_destroy_releases_pending_arrival_without_double_free()
{
    test_platform_t platform{};
    platform_init(&platform);
    cy_test_message_reset_counters();

    cy_future_t* const sub = cy_subscribe(platform.cy, cy_str("rx/subscriber/dispose"), 256U);
    TEST_ASSERT_NOT_NULL(sub);
    const cy_topic_t* const topic = cy_topic_find_by_name(platform.cy, cy_str("rx/subscriber/dispose"));
    TEST_ASSERT_NOT_NULL(topic);

    dispatch_message(&platform, topic, header_msg_best_effort, UINT64_C(0x4A1), UINT64_C(0xAB), 150, 0x5AU);
    assert_message_counters(0U, 1U);

    cy_future_destroy(sub); // Releases retained arrival in subscriber_dispose().
    assert_message_counters(1U, 0U);

    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy)); // Runs subscriber_destroy(); must not destroy again.
    assert_message_counters(1U, 0U);

    platform_deinit(&platform);
}

void test_api_subscriber_move_demotes_done_unless_liveness()
{
    test_platform_t platform{};
    platform_init(&platform);
    cy_test_message_reset_counters();

    cy_future_t* const sub = cy_subscribe(platform.cy, cy_str("rx/subscriber/move"), 256U);
    TEST_ASSERT_NOT_NULL(sub);
    const cy_topic_t* const topic = cy_topic_find_by_name(platform.cy, cy_str("rx/subscriber/move"));
    TEST_ASSERT_NOT_NULL(topic);

    dispatch_message(&platform, topic, header_msg_best_effort, UINT64_C(0x501), UINT64_C(0xD1), 100, 0xA1U);
    TEST_ASSERT_TRUE(cy_future_done(sub));
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_future_error(sub));

    const cy_arrival_t moved = cy_arrival_move(sub);
    TEST_ASSERT_NOT_NULL(moved.message.content);
    cy_message_refcount_dec(moved.message.content);

    TEST_ASSERT_FALSE(cy_future_done(sub));
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_future_error(sub));

    cy_subscriber_timeout_set(sub, 10);
    platform.now = 200;
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    TEST_ASSERT_TRUE(cy_future_done(sub));
    TEST_ASSERT_EQUAL_INT(CY_ERR_LIVENESS, cy_future_error(sub));

    const cy_arrival_t none = cy_arrival_move(sub);
    TEST_ASSERT_NULL(none.message.content);
    TEST_ASSERT_TRUE(cy_future_done(sub));
    TEST_ASSERT_EQUAL_INT(CY_ERR_LIVENESS, cy_future_error(sub));

    cy_future_destroy(sub);
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    platform_deinit(&platform);
}

void test_api_subscriber_borrow_is_nondestructive()
{
    test_platform_t platform{};
    platform_init(&platform);
    cy_test_message_reset_counters();

    cy_future_t* const sub = cy_subscribe(platform.cy, cy_str("rx/subscriber/borrow"), 256U);
    TEST_ASSERT_NOT_NULL(sub);
    const cy_topic_t* const topic = cy_topic_find_by_name(platform.cy, cy_str("rx/subscriber/borrow"));
    TEST_ASSERT_NOT_NULL(topic);

    dispatch_message(&platform, topic, header_msg_best_effort, UINT64_C(0x502), UINT64_C(0xD2), 101, 0xB1U);
    TEST_ASSERT_TRUE(cy_future_done(sub));

    const cy_arrival_t first_borrow = cy_arrival_borrow(sub);
    TEST_ASSERT_NOT_NULL(first_borrow.message.content);
    TEST_ASSERT_EQUAL_UINT64(UINT64_C(0x502), first_borrow.breadcrumb.message_tag);

    const cy_arrival_t second_borrow = cy_arrival_borrow(sub);
    TEST_ASSERT_NOT_NULL(second_borrow.message.content);
    TEST_ASSERT_TRUE(first_borrow.message.content == second_borrow.message.content);
    TEST_ASSERT_TRUE(cy_future_done(sub));

    const cy_arrival_t moved = cy_arrival_move(sub);
    TEST_ASSERT_NOT_NULL(moved.message.content);
    TEST_ASSERT_TRUE(moved.message.content == first_borrow.message.content);
    cy_message_refcount_dec(moved.message.content);

    TEST_ASSERT_FALSE(cy_future_done(sub));

    cy_future_destroy(sub);
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    platform_deinit(&platform);
}

void test_api_subscriber_overwrite_latest_wins_and_count()
{
    test_platform_t platform{};
    platform_init(&platform);
    cy_test_message_reset_counters();

    cy_future_t* const sub = cy_subscribe(platform.cy, cy_str("rx/subscriber/overwrite"), 256U);
    TEST_ASSERT_NOT_NULL(sub);
    const cy_topic_t* const topic = cy_topic_find_by_name(platform.cy, cy_str("rx/subscriber/overwrite"));
    TEST_ASSERT_NOT_NULL(topic);

    dispatch_message(&platform, topic, header_msg_best_effort, UINT64_C(0x601), UINT64_C(0xD3), 110, 0x11U);
    assert_message_counters(0U, 1U);
    dispatch_message(&platform, topic, header_msg_best_effort, UINT64_C(0x602), UINT64_C(0xD3), 111, 0x22U);
    assert_message_counters(1U, 1U); // subscriber_notify() drops the previous retained message.

    TEST_ASSERT_EQUAL_UINT64(UINT64_C(2), cy_arrival_count(sub));
    const cy_arrival_t moved = cy_arrival_move(sub);
    TEST_ASSERT_NOT_NULL(moved.message.content);
    TEST_ASSERT_EQUAL_UINT64(UINT64_C(0x602), moved.breadcrumb.message_tag);

    unsigned char first = 0x00U;
    TEST_ASSERT_EQUAL_size_t(1U, cy_message_read(moved.message.content, 0U, 1U, &first));
    TEST_ASSERT_EQUAL_UINT8(0x22U, first);
    cy_message_refcount_dec(moved.message.content);
    assert_message_counters(2U, 0U);

    TEST_ASSERT_FALSE(cy_future_done(sub));
    TEST_ASSERT_EQUAL_size_t(0U, cy_test_message_live_count());

    cy_future_destroy(sub);
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    assert_message_counters(2U, 0U);
    platform_deinit(&platform);
}

void test_api_subscriber_arrival_count_excludes_reliable_duplicates()
{
    test_platform_t platform{};
    platform_init(&platform);
    cy_test_message_reset_counters();

    cy_future_t* const sub = cy_subscribe(platform.cy, cy_str("rx/subscriber/count"), 256U);
    TEST_ASSERT_NOT_NULL(sub);
    const cy_topic_t* const topic = cy_topic_find_by_name(platform.cy, cy_str("rx/subscriber/count"));
    TEST_ASSERT_NOT_NULL(topic);

    dispatch_message(&platform, topic, header_msg_reliable, UINT64_C(0x701), UINT64_C(0xD4), 120, 0x31U);
    dispatch_message(&platform, topic, header_msg_reliable, UINT64_C(0x701), UINT64_C(0xD4), 121, 0x32U);
    TEST_ASSERT_EQUAL_UINT64(UINT64_C(1), cy_arrival_count(sub));

    const cy_arrival_t first = cy_arrival_move(sub);
    TEST_ASSERT_NOT_NULL(first.message.content);
    unsigned char first_payload = 0x00U;
    TEST_ASSERT_EQUAL_size_t(1U, cy_message_read(first.message.content, 0U, 1U, &first_payload));
    TEST_ASSERT_EQUAL_UINT8(0x31U, first_payload);
    cy_message_refcount_dec(first.message.content);

    dispatch_message(&platform, topic, header_msg_reliable, UINT64_C(0x702), UINT64_C(0xD4), 122, 0x33U);
    TEST_ASSERT_EQUAL_UINT64(UINT64_C(2), cy_arrival_count(sub));

    const cy_arrival_t second = cy_arrival_move(sub);
    TEST_ASSERT_NOT_NULL(second.message.content);
    cy_message_refcount_dec(second.message.content);

    cy_future_destroy(sub);
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    platform_deinit(&platform);
}

void test_api_subscriber_timeout_set_resets_and_disables_liveness()
{
    test_platform_t platform{};
    platform_init(&platform);
    cy_test_message_reset_counters();

    platform.now           = 0;
    cy_future_t* const sub = cy_subscribe(platform.cy, cy_str("rx/subscriber/timeout"), 256U);
    TEST_ASSERT_NOT_NULL(sub);

    platform.now = 100;
    TEST_ASSERT_EQUAL_INT64(100, platform.now);
    cy_subscriber_timeout_set(sub, 10);
    TEST_ASSERT_EQUAL_INT(10, cy_subscriber_timeout(sub));

    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    TEST_ASSERT_TRUE(cy_future_done(sub));
    TEST_ASSERT_EQUAL_INT(CY_ERR_LIVENESS, cy_future_error(sub));

    cy_subscriber_timeout_set(sub, 1000);
    TEST_ASSERT_EQUAL_INT(1000, cy_subscriber_timeout(sub));
    TEST_ASSERT_FALSE(cy_future_done(sub));
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_future_error(sub));

    platform.now = 2000;
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    TEST_ASSERT_TRUE(cy_future_done(sub));
    TEST_ASSERT_EQUAL_INT(CY_ERR_LIVENESS, cy_future_error(sub));
    TEST_ASSERT_EQUAL_INT64(2000, platform.now);

    cy_subscriber_timeout_set(sub, 0);
    TEST_ASSERT_EQUAL_INT(0, cy_subscriber_timeout(sub));
    TEST_ASSERT_FALSE(cy_future_done(sub));
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_future_error(sub));

    platform.now = 5000;
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    TEST_ASSERT_FALSE(cy_future_done(sub));
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_future_error(sub));

    cy_future_destroy(sub);
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    platform_deinit(&platform);
}

// The liveness timeout is counted from the delivery of the last message. The message timestamp may be much older if the
// message takes long to receive or if it is held in the reordering window.
void test_api_subscriber_liveness_is_counted_from_delivery()
{
    for (const bool ordered : { false, true }) {
        test_platform_t platform{};
        platform_init(&platform);
        cy_test_message_reset_counters();
        platform.now           = 100'000'000;
        cy_future_t* const sub = ordered ? cy_subscribe_ordered(platform.cy, cy_str("rx/slow"), 256U, 30'000'000)
                                         : cy_subscribe(platform.cy, cy_str("rx/slow"), 256U);
        TEST_ASSERT_NOT_NULL(sub);
        const cy_topic_t* const topic = cy_topic_find_by_name(platform.cy, cy_str("rx/slow"));
        TEST_ASSERT_NOT_NULL(topic);
        cy_subscriber_timeout_set(sub, 5'000'000);

        // The first message of an ordered subscriber is held until the window expires.
        platform.now += 20'000'000;
        dispatch_message(&platform, topic, header_msg_reliable, 0x1234U, 0xAAU, platform.now - 20'000'000, 0x11U);
        platform.now += ordered ? 10'000'000 : 0;
        for (std::size_t i = 0U; i < 2U; i++) {
            TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
            TEST_ASSERT_EQUAL_UINT64(1U, cy_arrival_count(sub));
            TEST_ASSERT_EQUAL_INT(CY_OK, cy_future_error(sub));
            platform.now += 4'999'999 * static_cast<cy_us_t>(1U - i);
        }
        cy_subscriber_timeout_set(sub, 5'000'000); // Does not count anew.
        platform.now += 2;
        TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
        TEST_ASSERT_EQUAL_INT(CY_ERR_LIVENESS, cy_future_error(sub));

        cy_future_destroy(sub);
        TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
        platform_deinit(&platform);
    }
}

void test_api_subscriber_ordered_liveness_can_fire_with_interned_messages()
{
    test_platform_t platform{};
    platform_init(&platform);
    cy_test_message_reset_counters();

    platform.now           = 100;
    cy_future_t* const sub = cy_subscribe_ordered(platform.cy, cy_str("rx/subscriber/ordered/liveness"), 256U, 200);
    TEST_ASSERT_NOT_NULL(sub);
    cy_subscriber_timeout_set(sub, 30);

    const cy_topic_t* const topic = cy_topic_find_by_name(platform.cy, cy_str("rx/subscriber/ordered/liveness"));
    TEST_ASSERT_NOT_NULL(topic);

    dispatch_message(&platform, topic, header_msg_best_effort, UINT64_C(8), UINT64_C(0xD5), 110, 0x55U);
    TEST_ASSERT_NULL(cy_arrival_borrow(sub).message.content);
    TEST_ASSERT_FALSE(cy_future_done(sub));

    platform.now = 131;
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    TEST_ASSERT_TRUE(cy_future_done(sub));
    TEST_ASSERT_EQUAL_INT(CY_ERR_LIVENESS, cy_future_error(sub));
    TEST_ASSERT_EQUAL_INT64(131, platform.now);

    cy_subscriber_timeout_set(sub, 0); // clear liveness for deterministic retrieval
    TEST_ASSERT_FALSE(cy_future_done(sub));
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_future_error(sub));

    platform.now = 500;
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    const cy_arrival_t moved = cy_arrival_move(sub);
    TEST_ASSERT_NOT_NULL(moved.message.content);
    TEST_ASSERT_EQUAL_UINT64(UINT64_C(8), moved.breadcrumb.message_tag);
    cy_message_refcount_dec(moved.message.content);

    cy_future_destroy(sub);
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    platform_deinit(&platform);
}

void test_api_subscriber_name_and_type_checks()
{
    test_platform_t platform{};
    platform_init(&platform);
    cy_test_message_reset_counters();

    cy_future_t* const sub = cy_subscribe(platform.cy, cy_str("rx/subscriber/meta/name"), 256U);
    TEST_ASSERT_NOT_NULL(sub);
    TEST_ASSERT_TRUE(cy_is_subscriber(sub));
    TEST_ASSERT_FALSE(cy_is_subscriber(nullptr));

    std::array<char, CY_TOPIC_NAME_MAX + 1U> name{};
    std::memset(name.data(), 0xA5, name.size());
    cy_subscriber_name(sub, name.data());
    TEST_ASSERT_EQUAL_STRING("rx/subscriber/meta/name", name.data());

    cy_publisher_t* const pub = cy_advertise(platform.cy, cy_str("rx/subscriber/meta/name"));
    TEST_ASSERT_NOT_NULL(pub);
    const std::array<unsigned char, 1> payload = { 0x42U };
    const cy_bytes_t                   msg     = { .size = payload.size(), .data = payload.data(), .next = nullptr };
    cy_future_t* const                 fut     = cy_publish_reliable(pub, platform.now + 1'000'000, msg);
    TEST_ASSERT_NOT_NULL(fut);
    TEST_ASSERT_FALSE(cy_is_subscriber(fut));

    std::memset(name.data(), 0xA5, name.size());
    cy_subscriber_name(fut, name.data());
    TEST_ASSERT_EQUAL_STRING("", name.data());
    std::memset(name.data(), 0xA5, name.size());
    cy_subscriber_name(nullptr, name.data());
    TEST_ASSERT_EQUAL_STRING("", name.data());
    cy_subscriber_name(sub, nullptr); // NULL-safe

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    cy_future_destroy(sub);
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    platform_deinit(&platform);
}

void test_api_subscriber_wrappers_reject_wrong_future_and_null()
{
    test_platform_t platform{};
    platform_init(&platform);
    cy_test_message_reset_counters();

    TEST_ASSERT_NULL(cy_subscribe(nullptr, cy_str("rx/subscriber/null"), 64U));
    TEST_ASSERT_NULL(cy_subscribe_ordered(nullptr, cy_str("rx/subscriber/null/ordered"), 64U, 1));
    TEST_ASSERT_NULL(cy_subscribe_ordered(platform.cy, cy_str("rx/subscriber/ordered/invalid"), 64U, -1));

    cy_publisher_t* const pub = cy_advertise(platform.cy, cy_str("rx/subscriber/wrong/type"));
    TEST_ASSERT_NOT_NULL(pub);
    const std::array<unsigned char, 1> payload = { 0xAAU };
    const cy_bytes_t                   msg     = { .size = payload.size(), .data = payload.data(), .next = nullptr };
    cy_future_t* const                 fut     = cy_publish_reliable(pub, platform.now + 1'000'000, msg);
    TEST_ASSERT_NOT_NULL(fut);
    TEST_ASSERT_FALSE(cy_is_subscriber(fut));

    const cy_arrival_t borrow_null  = cy_arrival_borrow(nullptr);
    const cy_arrival_t borrow_wrong = cy_arrival_borrow(fut);
    TEST_ASSERT_NULL(borrow_null.message.content);
    TEST_ASSERT_NULL(borrow_wrong.message.content);

    const cy_arrival_t move_null  = cy_arrival_move(nullptr);
    const cy_arrival_t move_wrong = cy_arrival_move(fut);
    TEST_ASSERT_NULL(move_null.message.content);
    TEST_ASSERT_NULL(move_wrong.message.content);

    TEST_ASSERT_EQUAL_UINT64(UINT64_C(0), cy_arrival_count(nullptr));
    TEST_ASSERT_EQUAL_UINT64(UINT64_C(0), cy_arrival_count(fut));
    TEST_ASSERT_EQUAL_INT64(0, cy_subscriber_timeout(nullptr));
    TEST_ASSERT_EQUAL_INT64(0, cy_subscriber_timeout(fut));

    cy_subscriber_timeout_set(nullptr, 123);
    cy_subscriber_timeout_set(fut, 123);

    cy_future_destroy(fut);
    cy_unadvertise(pub);
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    platform_deinit(&platform);
}

void test_api_subscriber_substitutions_contract()
{
    test_platform_t platform{};
    platform_init(&platform);
    cy_test_message_reset_counters();

    static constexpr const char* match_topic_name = "rx/subst/one/two/three";
    static constexpr const char* other_topic_name = "rx/not_subst/topic";

    const auto derive_topic_hash = [&](const char* const topic_name) -> std::uint64_t {
        cy_publisher_t* const pub = cy_advertise(platform.cy, cy_str(topic_name));
        TEST_ASSERT_NOT_NULL(pub);
        const std::uint64_t out = cy_topic_hash(cy_publisher_topic(pub));
        cy_unadvertise(pub);
        TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
        const cy_topic_t* const retained = cy_topic_find_by_name(platform.cy, cy_str(topic_name));
        TEST_ASSERT_NOT_NULL(retained); // Topic retention is lazy: explicit topics are demoted to implicit first.
        TEST_ASSERT_EQUAL_UINT64(out, cy_topic_hash(retained));
        return out;
    };

    const std::uint64_t match_topic_hash = derive_topic_hash(match_topic_name);
    const std::uint64_t other_topic_hash = derive_topic_hash(other_topic_name);

    cy_future_t* const sub_verbatim      = cy_subscribe(platform.cy, cy_str("rx/subst/verbatim"), 256U);
    cy_future_t* const sub_pattern       = cy_subscribe(platform.cy, cy_str("rx/subst/*/>"), 256U);
    cy_future_t* const sub_pattern_2     = cy_subscribe(platform.cy, cy_str("rx/subst/*/>"), 256U);
    cy_future_t* const sub_pattern_other = cy_subscribe(platform.cy, cy_str("rx/other/*"), 256U);
    TEST_ASSERT_NOT_NULL(sub_verbatim);
    TEST_ASSERT_NOT_NULL(sub_pattern);
    TEST_ASSERT_NOT_NULL(sub_pattern_2);
    TEST_ASSERT_NOT_NULL(sub_pattern_other);

    const auto dispatch_gossip =
      [&](const std::uint64_t hash, const char* const topic_name, const std::uint64_t remote_id) {
          std::array<unsigned char, 256U> wire{};
          const std::size_t size = make_gossip_header(wire.data(), wire.size(), 3U, 0, hash, 0U, cy_str(topic_name));
          TEST_ASSERT_TRUE(size > 0U);
          const cy_lane_t lane = { .id = remote_id, .ctx = { { 0 } }, .prio = cy_prio_nominal };
          dispatch_raw(&platform, wire.data(), size, lane, nullptr, 200);
      };
    dispatch_gossip(match_topic_hash, match_topic_name, UINT64_C(0xE1));
    dispatch_gossip(other_topic_hash, other_topic_name, UINT64_C(0xE2));

    const cy_topic_t* const topic_verbatim = cy_topic_find_by_name(platform.cy, cy_str("rx/subst/verbatim"));
    const cy_topic_t* const topic_match    = cy_topic_find_by_name(platform.cy, cy_str(match_topic_name));
    const cy_topic_t* const topic_other    = cy_topic_find_by_name(platform.cy, cy_str(other_topic_name));
    TEST_ASSERT_NOT_NULL(topic_verbatim);
    TEST_ASSERT_NOT_NULL(topic_match);
    TEST_ASSERT_NOT_NULL(topic_other);

    const cy_substitution_set_t verbatim_set = cy_subscriber_substitutions(sub_verbatim, topic_verbatim);
    TEST_ASSERT_EQUAL_size_t(0U, verbatim_set.count);
    TEST_ASSERT_NOT_NULL(verbatim_set.substitutions);

    const cy_substitution_set_t verbatim_null_topic = cy_subscriber_substitutions(sub_verbatim, nullptr);
    TEST_ASSERT_EQUAL_size_t(0U, verbatim_null_topic.count);
    TEST_ASSERT_NOT_NULL(verbatim_null_topic.substitutions);

    const cy_substitution_set_t invalid_future = cy_subscriber_substitutions(nullptr, topic_match);
    TEST_ASSERT_EQUAL_size_t(0U, invalid_future.count);
    TEST_ASSERT_NULL(invalid_future.substitutions);

    const cy_substitution_set_t pattern_null_topic = cy_subscriber_substitutions(sub_pattern, nullptr);
    TEST_ASSERT_EQUAL_size_t(0U, pattern_null_topic.count);
    TEST_ASSERT_NULL(pattern_null_topic.substitutions);

    const cy_substitution_set_t pattern_match = cy_subscriber_substitutions(sub_pattern, topic_match);
    TEST_ASSERT_EQUAL_size_t(3U, pattern_match.count);
    TEST_ASSERT_NOT_NULL(pattern_match.substitutions);
    TEST_ASSERT_EQUAL_size_t(0U, pattern_match.substitutions[0].ordinal);
    TEST_ASSERT_EQUAL_size_t(1U, pattern_match.substitutions[1].ordinal);
    TEST_ASSERT_EQUAL_size_t(1U, pattern_match.substitutions[2].ordinal);
    TEST_ASSERT_EQUAL_size_t(3U, pattern_match.substitutions[0].str.len);
    TEST_ASSERT_EQUAL_size_t(3U, pattern_match.substitutions[1].str.len);
    TEST_ASSERT_EQUAL_size_t(5U, pattern_match.substitutions[2].str.len);
    TEST_ASSERT_EQUAL_MEMORY("one", pattern_match.substitutions[0].str.str, pattern_match.substitutions[0].str.len);
    TEST_ASSERT_EQUAL_MEMORY("two", pattern_match.substitutions[1].str.str, pattern_match.substitutions[1].str.len);
    TEST_ASSERT_EQUAL_MEMORY("three", pattern_match.substitutions[2].str.str, pattern_match.substitutions[2].str.len);

    // Two subscribers share one pattern root. Request substitutions for the non-head subscriber to force a full scan.
    const cy_substitution_set_t pattern_match_non_head = cy_subscriber_substitutions(sub_pattern, topic_match);
    TEST_ASSERT_EQUAL_size_t(3U, pattern_match_non_head.count);
    TEST_ASSERT_NOT_NULL(pattern_match_non_head.substitutions);

    const cy_substitution_set_t pattern_mismatch = cy_subscriber_substitutions(sub_pattern, topic_other);
    TEST_ASSERT_EQUAL_size_t(0U, pattern_mismatch.count);
    TEST_ASSERT_NULL(pattern_mismatch.substitutions);

    // Topic has couplings but not for this pattern root; scan must exhaust and return empty.
    const cy_substitution_set_t pattern_scan_exhaust = cy_subscriber_substitutions(sub_pattern_other, topic_match);
    TEST_ASSERT_EQUAL_size_t(0U, pattern_scan_exhaust.count);
    TEST_ASSERT_NULL(pattern_scan_exhaust.substitutions);

    cy_future_destroy(sub_verbatim);
    cy_future_destroy(sub_pattern);
    cy_future_destroy(sub_pattern_2);
    cy_future_destroy(sub_pattern_other);
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    platform_deinit(&platform);
}

void test_api_subscriber_liveness_error_clears_on_arrival()
{
    test_platform_t platform{};
    platform_init(&platform);
    cy_test_message_reset_counters();

    platform.now           = 0;
    cy_future_t* const sub = cy_subscribe(platform.cy, cy_str("rx/subscriber/liveness/recover"), 256U);
    TEST_ASSERT_NOT_NULL(sub);
    const cy_topic_t* const topic = cy_topic_find_by_name(platform.cy, cy_str("rx/subscriber/liveness/recover"));
    TEST_ASSERT_NOT_NULL(topic);

    cy_subscriber_timeout_set(sub, 10);
    platform.now = 20;
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    TEST_ASSERT_TRUE(cy_future_done(sub));
    TEST_ASSERT_EQUAL_INT(CY_ERR_LIVENESS, cy_future_error(sub));

    dispatch_message(&platform, topic, header_msg_best_effort, UINT64_C(0x991), UINT64_C(0xE1), 21, 0x5AU);
    TEST_ASSERT_TRUE(cy_future_done(sub));
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_future_error(sub));

    const cy_arrival_t moved = cy_arrival_move(sub);
    TEST_ASSERT_NOT_NULL(moved.message.content);
    cy_message_refcount_dec(moved.message.content);

    TEST_ASSERT_FALSE(cy_future_done(sub));
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_future_error(sub));

    cy_future_destroy(sub);
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    platform_deinit(&platform);
}

void test_api_subscriber_callback_set_after_completion_invokes_immediately()
{
    test_platform_t platform{};
    platform_init(&platform);
    cy_test_message_reset_counters();

    self_unsub_capture_t capture{};
    cy_future_t* const   sub = cy_subscribe(platform.cy, cy_str("rx/subscriber/callback/after"), 256U);
    TEST_ASSERT_NOT_NULL(sub);
    const cy_topic_t* const topic = cy_topic_find_by_name(platform.cy, cy_str("rx/subscriber/callback/after"));
    TEST_ASSERT_NOT_NULL(topic);

    dispatch_message(&platform, topic, header_msg_best_effort, UINT64_C(0x801), UINT64_C(0xD6), 140, 0x44U);
    TEST_ASSERT_TRUE(cy_future_done(sub));

    cy_user_context_t ctx = CY_USER_CONTEXT_EMPTY;
    ctx.ptr[0]            = &capture;
    cy_future_context_set(sub, ctx);
    cy_future_callback_set(sub, on_arrival_count_only);
    TEST_ASSERT_EQUAL_size_t(1U, capture.count);
    TEST_ASSERT_FALSE(cy_future_done(sub));

    cy_future_callback_set(sub, on_arrival_count_only); // already set -> no immediate re-invocation
    TEST_ASSERT_EQUAL_size_t(1U, capture.count);

    cy_future_destroy(sub);
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    platform_deinit(&platform);
}

void test_api_multicast_msg_ignores_reserved_bits() { check_reserved_bits_are_ignored(true); }

void test_api_gossip_rejects_invalid_lage()
{
    // Deliver a gossip message with out-of-range lage values; these must be rejected.
    // This covers the branch at line 4825 for the gossip path.
    test_platform_t platform{};
    platform_init(&platform);
    cy_test_message_reset_counters();

    // Create a topic so the gossip has something to reference.
    cy_publisher_t* const pub = cy_advertise(platform.cy, cy_str("rx/gossip/lage"));
    TEST_ASSERT_NOT_NULL(pub);
    const cy_topic_t* const topic = cy_publisher_topic(pub);
    TEST_ASSERT_NOT_NULL(topic);
    const std::uint64_t hash = cy_topic_hash(topic);

    // Construct a gossip header with lage=36 (LAGE_MAX+1, invalid).
    std::array<unsigned char, 256U> wire{};
    const std::size_t size = make_gossip_header(wire.data(), wire.size(), 3U, 36, hash, 0U, cy_str("rx/gossip/lage"));
    TEST_ASSERT_TRUE(size > 0U);
    const cy_lane_t lane = { .id = UINT64_C(0xC01), .ctx = { { 0 } }, .prio = cy_prio_nominal };

    dispatch_raw(&platform, wire.data(), size, lane, nullptr, 400);
    // The gossip should be silently dropped; no crash, no state change.
    TEST_ASSERT_EQUAL_size_t(0U, platform.unicast_count);

    // Also test with lage = -2 (below LAGE_MIN = -1).
    const std::size_t size2 = make_gossip_header(wire.data(), wire.size(), 3U, -2, hash, 0U, cy_str("rx/gossip/lage"));
    TEST_ASSERT_TRUE(size2 > 0U);
    dispatch_raw(&platform, wire.data(), size2, lane, nullptr, 401);
    TEST_ASSERT_EQUAL_size_t(0U, platform.unicast_count);

    cy_unadvertise(pub);
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    platform_deinit(&platform);
}
/// When a subscriber is destroyed (disposed) but a second subscriber on the same topic is still alive,
/// a message arriving should be delivered only to the live subscriber -- the disposed one early-returns.
void test_api_disposed_subscriber_skipped_on_message()
{
    test_platform_t platform{};
    platform_init(&platform);
    cy_test_message_reset_counters();

    // Create two subscribers on the same topic.
    self_unsub_capture_t capture_live{};
    cy_future_t* const   sub_live = cy_subscribe(platform.cy, cy_str("rx/disposed/test"), 256U);
    TEST_ASSERT_NOT_NULL(sub_live);
    cy_user_context_t context_live = CY_USER_CONTEXT_EMPTY;
    context_live.ptr[0]            = &capture_live;
    cy_future_context_set(sub_live, context_live);
    cy_future_callback_set(sub_live, on_arrival_count_only);

    self_unsub_capture_t capture_doomed{};
    cy_future_t* const   sub_doomed = cy_subscribe(platform.cy, cy_str("rx/disposed/test"), 256U);
    TEST_ASSERT_NOT_NULL(sub_doomed);
    cy_user_context_t context_doomed = CY_USER_CONTEXT_EMPTY;
    context_doomed.ptr[0]            = &capture_doomed;
    cy_future_context_set(sub_doomed, context_doomed);
    cy_future_callback_set(sub_doomed, on_arrival_count_only);

    const cy_topic_t* const topic = cy_topic_find_by_name(platform.cy, cy_str("rx/disposed/test"));
    TEST_ASSERT_NOT_NULL(topic);

    // Dispose the doomed subscriber but do NOT spin yet -- it is now disposed but not yet destroyed.
    cy_future_destroy(sub_doomed);

    // Now dispatch a message. The disposed subscriber should be skipped, the live one should get it.
    dispatch_message(&platform, topic, header_msg_best_effort, UINT64_C(0x7001), UINT64_C(0xDE), 100, 0x77U);

    TEST_ASSERT_EQUAL_size_t(1U, capture_live.count);
    TEST_ASSERT_EQUAL_size_t(0U, capture_doomed.count); // Disposed subscriber did NOT receive the message.

    // Spin to complete the deferred destruction.
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));

    cy_future_destroy(sub_live);
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));

    platform_deinit(&platform);
}

std::uint8_t log_seqno(const std::uint64_t seqno) { return static_cast<std::uint8_t>(std::bit_width(seqno + 1U) - 1); }

/// The fields that make_message_header() does not cover.
struct session_fields_t
{
    std::uint8_t log_seqno;
    std::uint8_t log_timeout;
    std::uint8_t log_backlog;
    cy_us_t      duration = 0; ///< How long it takes to receive the message.
};

void dispatch_message_in_session(test_platform_t* const  self,
                                 const cy_topic_t* const topic,
                                 const std::uint8_t      type,
                                 const std::uint64_t     tag,
                                 const session_fields_t  fields)
{
    std::array<unsigned char, header_bytes + 1U> wire{};
    make_message_header(wire.data(), type, tag, cy_topic_hash(topic));
    const std::uint32_t bits =
      fields.log_seqno + (std::uint32_t{ fields.log_timeout } * 64U) + (std::uint32_t{ fields.log_backlog } * 1024U);
    wire[1] = static_cast<unsigned char>(bits & 0xFFU);
    wire[2] = static_cast<unsigned char>(0xE0U | (bits >> 8U)); // The reserved bits must be ignored.
    dispatch_raw(self,
                 wire.data(),
                 wire.size(),
                 cy_lane_t{ .id = UINT64_C(0xABC), .ctx = { { 0 } }, .prio = cy_prio_nominal },
                 nullptr,
                 self->now - fields.duration);
}

/// The log-backlog tells which messages are finished; they are neither delivered nor acknowledged, as they could be
/// copies that were delayed in transit. This also applies to those that were accepted earlier.
/// Anything newer is new unless it was accepted, no matter how far away it is. If the log-seqno does not match, the
/// publisher has restarted.
void test_api_reliable_finished_is_refused()
{
    for (const std::uint64_t first : { UINT64_C(0xF00000000000), UINT64_C(0) - 10'000U }) { // Including a wraparound.
        for (const std::uint8_t mark_type : { header_msg_best_effort, header_msg_reliable }) {
            test_platform_t platform{};
            platform_init(&platform);
            cy_test_message_reset_counters();

            cy_future_t* const sub = cy_subscribe(platform.cy, cy_str("rx/old"), 256U);
            TEST_ASSERT_NOT_NULL(sub);
            const cy_topic_t* const topic = cy_topic_find_by_name(platform.cy, cy_str("rx/old"));
            TEST_ASSERT_NOT_NULL(topic);

            const auto send = [&](const std::uint8_t  type,
                                  const std::uint64_t seqno,
                                  const std::uint8_t  log_backlog,
                                  const bool          expect_arrival,
                                  const bool          expect_ack) {
                const std::uint64_t arrivals = cy_arrival_count(sub);
                const std::size_t   acks     = platform.unicast_count;
                dispatch_message_in_session(
                  &platform,
                  topic,
                  type,
                  first + seqno,
                  { .log_seqno = log_seqno(seqno), .log_timeout = 0U, .log_backlog = log_backlog });
                TEST_ASSERT_EQUAL_UINT64(arrivals + (expect_arrival ? 1U : 0U), cy_arrival_count(sub));
                TEST_ASSERT_EQUAL_size_t(acks + (expect_ack ? 1U : 0U), platform.unicast_count);
            };
            send(header_msg_reliable, 100'000U, 7U, true, true);
            send(header_msg_reliable, 5'000U, 7U, true, true);
            send(header_msg_reliable, 0U, 7U, true, true);
            send(header_msg_reliable, 0U, 7U, false, true);
            send(mark_type, 100'001U, 0U, true, mark_type == header_msg_reliable); // At most 255 back from here.
            send(header_msg_reliable, 99'746U, 0U, true, true);
            send(header_msg_reliable, 99'745U, 0U, false, false);
            send(header_msg_reliable, 5'000U, 7U, false, false);
            send(header_msg_reliable, 0U, 7U, false, false); // The mark never moves back.
            send(header_msg_reliable, 100'000U, 7U, false, true);
            send(header_msg_reliable, 99'746U, 7U, false, true);
            send(header_msg_best_effort, 99'000U, 7U, true, false); // Never retransmitted, so always new.
            // Each log-backlog covers four times more than the previous one.
            for (std::uint8_t i = 1U; i < 8U; i++) {
                const std::uint64_t span  = UINT64_C(256) << (2U * i);
                const std::uint64_t seqno = 100'001U + (UINT64_C(10'000'000) * i);
                send(mark_type, seqno, i, true, mark_type == header_msg_reliable);
                send(header_msg_reliable, seqno - span + 1U, i, true, true);
                send(header_msg_reliable, seqno - span, i, false, false);
            }
            // A new session that starts with a tag that has been accepted in the old one.
            const std::uint64_t restart = first + 70'100'001U - (UINT64_C(256) << 14U) + 1U;
            for (const bool dup : { false, true }) {
                const std::uint64_t arrivals = cy_arrival_count(sub);
                dispatch_message_in_session(&platform, topic, header_msg_reliable, restart, { 0U, 0U, 0U });
                dispatch_message_in_session(&platform, topic, header_msg_reliable, restart + 1U, { 1U, 0U, 0U });
                TEST_ASSERT_EQUAL_UINT64(arrivals + (dup ? 0U : 2U), cy_arrival_count(sub));
            }

            cy_future_destroy(sub);
            TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
            platform_deinit(&platform);
        }
    }
}

/// Without subscribers, the messages that were accepted earlier are still acknowledged, but nothing is prolonged.
/// Otherwise, the remote could keep an unused topic forever.
void test_api_log_expiration_without_subscribers()
{
    constexpr cy_us_t log_lifetime   = 60'000'000 + 2'000'000;
    constexpr cy_us_t topic_lifetime = 600'000'000;
    test_platform_t   platform{};
    platform_init(&platform);
    cy_test_message_reset_counters();
    cy_future_t* const sub = cy_subscribe(platform.cy, cy_str("rx/unused"), 256U);
    TEST_ASSERT_NOT_NULL(sub);
    const auto topic = [&] { return cy_topic_find_by_name(platform.cy, cy_str("rx/unused")); };
    dispatch_message_in_session(&platform, topic(), header_msg_reliable, 0U, { 0U, 0U, 7U });
    cy_future_destroy(sub);
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    TEST_ASSERT_EQUAL_size_t(1U, platform.unicast_count);
    const std::size_t fragments = guarded_heap_allocated_fragments(&platform.core_heap);
    for (std::uint64_t i = 1U; topic() != nullptr; i++) {
        TEST_ASSERT_TRUE(platform.now <= topic_lifetime);
        const bool known = platform.now <= log_lifetime;
        dispatch_message_in_session(&platform, topic(), header_msg_reliable, 0U, { 0U, 0U, 7U });
        TEST_ASSERT_EQUAL_UINT8(known ? header_msg_ack : header_msg_nack, platform.last_unicast.front());
        dispatch_message_in_session(&platform, topic(), header_msg_reliable, i, { 0U, 0U, 7U }); // Another session.
        TEST_ASSERT_EQUAL_UINT8(header_msg_nack, platform.last_unicast.front());
        dispatch_message_in_session(&platform, topic(), header_msg_best_effort, i, { 0U, 0U, 7U });
        TEST_ASSERT_EQUAL_size_t(1U + (2U * i), platform.unicast_count);
        TEST_ASSERT_EQUAL_size_t(fragments - (known ? 0U : 2U), guarded_heap_allocated_fragments(&platform.core_heap));
        platform.now += log_lifetime / 100;
        TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    }
    TEST_ASSERT_TRUE(platform.now > topic_lifetime);
    platform_deinit(&platform);
}

/// A negative acknowledgment tells the publisher to give up, so it is only sent if the node has unsubscribed. An
/// unknown topic may be about to be discovered. Multicast messages do not mean that the publisher expects a reply from
/// us.
void test_api_message_nack_conditions()
{
    enum class topic_t : std::uint8_t
    {
        unknown,
        unsubscribed,
        advertised,
        subscribed,
    };
    for (const topic_t kind : { topic_t::unknown, topic_t::unsubscribed, topic_t::advertised, topic_t::subscribed }) {
        for (const bool unicast : { false, true }) {
            for (const std::uint8_t type : { header_msg_best_effort, header_msg_reliable }) {
                test_platform_t platform{};
                platform_init(&platform);
                cy_test_message_reset_counters();
                static constexpr const char* name  = "rx/nack";
                const bool                   known = kind != topic_t::unknown;
                cy_future_t* const           sub   = known ? cy_subscribe(platform.cy, cy_str(name), 256U) : nullptr;
                cy_publisher_t* const        pub =
                  (kind == topic_t::advertised) ? cy_advertise(platform.cy, cy_str(name)) : nullptr;
                const std::uint64_t hash = rapidhash(name, std::strlen(name));
                TEST_ASSERT_EQUAL(known, cy_topic_find_by_hash(platform.cy, hash) != nullptr);
                if (known && (kind != topic_t::subscribed)) {
                    cy_future_destroy(sub);
                    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
                }

                platform.unicast_count = 0U;
                std::array<unsigned char, header_bytes> wire{};
                make_message_header(wire.data(), type, 1234U, hash);
                const cy_subject_reader_t reader = {
                    .subject_id = compute_subject_id(hash, 0U, static_cast<std::uint32_t>(CY_SUBJECT_ID_MODULUS_16bit)),
                    .extent     = 0U,
                };
                const cy_lane_t lane = { .id = 1U, .ctx = { { 0 } }, .prio = cy_prio_nominal };
                dispatch_raw(&platform, wire.data(), wire.size(), lane, unicast ? nullptr : &reader, platform.now);

                const bool reliable = type == header_msg_reliable;
                const bool ack      = reliable && (kind == topic_t::subscribed);
                const bool nack     = reliable && unicast && known && (kind != topic_t::subscribed);
                TEST_ASSERT_EQUAL_size_t((ack || nack) ? 1U : 0U, platform.unicast_count);
                if (ack || nack) {
                    TEST_ASSERT_EQUAL_UINT8(ack ? header_msg_ack : header_msg_nack, platform.last_unicast.front());
                }

                if (kind == topic_t::subscribed) {
                    cy_future_destroy(sub);
                }
                if (pub != nullptr) {
                    cy_unadvertise(pub);
                }
                TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
                platform_deinit(&platform);
            }
        }
    }
}

struct subscribe_in_callback_t
{
    test_platform_t* platform = nullptr;
    cy_future_t*     created  = nullptr;
    bool             oom      = false; ///< If true, there is no more memory afterward.
};

extern "C" void on_arrival_subscribe_ordered(cy_future_t* const sub)
{
    auto* const self = static_cast<subscribe_in_callback_t*>(cy_future_context(sub).ptr[0]);
    if (self->created == nullptr) {
        self->created = cy_subscribe_ordered(self->platform->cy, cy_str("rx/callback/*"), 256U, 0);
        TEST_ASSERT_NOT_NULL(self->created);
        self->platform->alloc_counter       = 0U;
        self->platform->fail_after_n_allocs = self->oom ? 0U : SIZE_MAX;
    }
}

/// An ordered subscriber is created while a message is being delivered. It must not report an error merely because
/// there is no state for it yet. If the state cannot be created, this has to be reported.
void test_api_ordered_subscriber_created_in_callback()
{
    for (const std::uint8_t type : { header_msg_best_effort, header_msg_reliable }) {
        test_platform_t platform{};
        platform_init(&platform);
        cy_test_message_reset_counters();
        cy_future_t* const      pattern  = cy_subscribe(platform.cy, cy_str("rx/callback/*"), 256U);
        cy_future_t* const      verbatim = cy_subscribe(platform.cy, cy_str("rx/callback/a"), 256U);
        subscribe_in_callback_t context{ .platform = &platform };
        TEST_ASSERT_NOT_NULL(pattern);
        TEST_ASSERT_NOT_NULL(verbatim);
        cy_future_context_set(verbatim, cy_user_context_t{ { &context } });
        cy_future_callback_set(verbatim, on_arrival_subscribe_ordered);
        const cy_topic_t* const topic = cy_topic_find_by_name(platform.cy, cy_str("rx/callback/a"));
        dispatch_message_in_session(&platform, topic, type, 0U, { 0U, 0U, 0U });
        TEST_ASSERT_NOT_NULL(context.created);
        TEST_ASSERT_EQUAL_INT(CY_OK, cy_future_error(context.created));
        TEST_ASSERT_EQUAL_size_t(0U, platform.async_error_count);
        dispatch_message_in_session(&platform, topic, type, 1U, { 1U, 0U, 0U });
        platform.now++;
        TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
        TEST_ASSERT_TRUE(cy_arrival_count(context.created) > 0U);
        TEST_ASSERT_EQUAL_UINT64(2U, cy_arrival_count(pattern));
        cy_future_destroy(pattern);
        cy_future_destroy(verbatim);
        cy_future_destroy(context.created);
        TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
        platform_deinit(&platform);
    }
}

void test_api_ordered_subscriber_created_in_callback_oom()
{
    test_platform_t platform{};
    platform_init(&platform);
    cy_test_message_reset_counters();
    cy_future_t* const      pattern  = cy_subscribe(platform.cy, cy_str("rx/callback/*"), 256U);
    cy_future_t* const      verbatim = cy_subscribe(platform.cy, cy_str("rx/callback/a"), 256U);
    subscribe_in_callback_t context{ .platform = &platform, .oom = true };
    TEST_ASSERT_NOT_NULL(pattern);
    TEST_ASSERT_NOT_NULL(verbatim);
    cy_future_context_set(verbatim, cy_user_context_t{ { &context } });
    cy_future_callback_set(verbatim, on_arrival_subscribe_ordered);
    const cy_topic_t* const topic = cy_topic_find_by_name(platform.cy, cy_str("rx/callback/a"));
    platform.expect_async_errors  = true;
    dispatch_message_in_session(&platform, topic, header_msg_reliable, 0U, { 0U, 0U, 0U });
    TEST_ASSERT_EQUAL_INT(CY_ERR_MEMORY, cy_future_error(context.created));
    TEST_ASSERT_EQUAL_size_t(1U, platform.async_error_count);
    TEST_ASSERT_EQUAL_size_t(1U, platform.unicast_count); // The others have accepted the message.
    cy_future_destroy(pattern);
    cy_future_destroy(verbatim);
    cy_future_destroy(context.created);
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    platform_deinit(&platform);
}

struct arrival_log_t
{
    std::vector<std::uint64_t> tags{};
};

extern "C" void on_arrival_log_tag(cy_future_t* const future)
{
    const cy_arrival_t arrival = cy_arrival_move(future);
    TEST_ASSERT_NOT_NULL(arrival.message.content);
    static_cast<arrival_log_t*>(cy_future_context(future).ptr[0])->tags.push_back(arrival.breadcrumb.message_tag);
    cy_message_refcount_dec(arrival.message.content);
}

/// A message from before a restart of the publisher may arrive after those from after it. It must not affect them, even
/// if the subscriber has not received anything from before the restart, so it cannot tell which session is the older
/// one.
void test_api_late_message_from_before_restart()
{
    constexpr std::uint64_t a = UINT64_C(1) << 40U;
    constexpr std::uint64_t b = UINT64_C(1) << 50U;
    for (const bool known : { false, true }) { // True if something is received before the restart.
        for (const std::uint8_t late_type : { header_msg_best_effort, header_msg_reliable }) {
            test_platform_t platform{};
            platform_init(&platform);
            cy_test_message_reset_counters();
            std::array<arrival_log_t, 2>      logs{};
            const std::array<cy_future_t*, 2> subs{ cy_subscribe(platform.cy, cy_str("rx/late"), 256U),
                                                    cy_subscribe_ordered(
                                                      platform.cy, cy_str("rx/late"), 256U, 1'000'000) };
            for (std::size_t i = 0U; i < subs.size(); i++) {
                TEST_ASSERT_NOT_NULL(subs.at(i));
                cy_future_context_set(subs.at(i), cy_user_context_t{ { &logs.at(i) } });
                cy_future_callback_set(subs.at(i), on_arrival_log_tag);
            }
            const cy_topic_t* const topic = cy_topic_find_by_name(platform.cy, cy_str("rx/late"));
            // The tags that are received by the two subscribers.
            using tags_t    = std::vector<std::uint64_t>;
            const auto send = [&](const std::uint8_t  type,
                                  const std::uint64_t first,
                                  const std::uint64_t seqno,
                                  const tags_t&       unordered,
                                  const tags_t&       ordered,
                                  const bool          ack) {
                const std::size_t acks = platform.unicast_count;
                platform.now += 1000;
                dispatch_message_in_session(&platform, topic, type, first + seqno, { log_seqno(seqno), 3U, 7U });
                TEST_ASSERT_TRUE(logs.at(0U).tags == unordered);
                TEST_ASSERT_TRUE(logs.at(1U).tags == ordered);
                TEST_ASSERT_EQUAL_size_t(acks + (ack ? 1U : 0U), platform.unicast_count);
                TEST_ASSERT_TRUE(!ack || (platform.last_unicast.front() == header_msg_ack));
                logs = {};
            };
            const bool late_ack = late_type == header_msg_reliable;
            if (known) {
                send(header_msg_reliable, a, 0U, { a }, { a }, true);
                send(header_msg_reliable, a, 2U, { a + 2U }, {}, true); // Held.
                send(header_msg_reliable, b, 0U, { b }, { a + 2U, b }, true);
                send(header_msg_reliable, a, 2U, {}, {}, true);
                send(late_type, a, 1U, { a + 1U }, {}, late_ack); // Too late for the ordered subscriber.
            } else {
                send(header_msg_reliable, b, 0U, { b }, { b }, true);
                send(late_type, a, 0U, { a }, { a }, late_ack);
            }
            send(header_msg_reliable, b, 0U, {}, {}, true); // The acknowledgment was lost.
            send(header_msg_reliable, b, 2U, { b + 2U }, {}, true);
            send(late_type, a, 3U, { a + 3U }, known ? tags_t{ a + 3U } : tags_t{}, late_ack);
            send(header_msg_reliable, b, 2U, {}, {}, true);
            send(header_msg_reliable, b, 1U, { b + 1U }, { b + 1U, b + 2U }, true);
            send(header_msg_reliable, b, 3U, { b + 3U }, { b + 3U }, true);

            for (cy_future_t* const sub : subs) {
                cy_future_destroy(sub);
            }
            TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
            platform_deinit(&platform);
        }
    }
}

/// If the publisher keeps restarting, there are never more than two states. Each of them lives for as long as
/// announced.
void test_api_memory_of_restarting_publisher()
{
    for (const bool ordered : { false, true }) {
        test_platform_t platform{};
        platform_init(&platform);
        cy_test_message_reset_counters();
        cy_future_t* const sub = ordered ? cy_subscribe_ordered(platform.cy, cy_str("rx/loop"), 256U, 1000)
                                         : cy_subscribe(platform.cy, cy_str("rx/loop"), 256U);
        TEST_ASSERT_NOT_NULL(sub);
        const cy_topic_t* const topic = cy_topic_find_by_name(platform.cy, cy_str("rx/loop"));
        const std::size_t       empty = guarded_heap_allocated_fragments(&platform.core_heap);
        const std::size_t       state = ordered ? 3U : 2U;
        const auto              spin  = [&] {
            for (int i = 0; i < 3; i++) { // The cleanup is done in small steps.
                TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
            }
            return guarded_heap_allocated_fragments(&platform.core_heap) - empty;
        };
        constexpr std::uint64_t count = 100U;
        for (std::uint64_t i = 1U; i <= count; i++) {
            const std::uint8_t log_timeout = (i < count) ? 3U : 0U; // 16 and 2 seconds.
            dispatch_message_in_session(&platform, topic, header_msg_reliable, i << 40U, { 0U, log_timeout, 7U });
            TEST_ASSERT_EQUAL_UINT64(i, cy_arrival_count(sub));
            TEST_ASSERT_EQUAL_size_t(std::min<std::uint64_t>(i, 2U) * state, spin());
        }
        platform.now += 62'000'000 + 1001;
        TEST_ASSERT_EQUAL_size_t(state, spin()); // The last one has expired earlier.
        dispatch_message_in_session(&platform, topic, header_msg_reliable, (count - 1U) << 40U, { 0U, 0U, 7U });
        TEST_ASSERT_EQUAL_UINT64(count, cy_arrival_count(sub));
        platform.now += 62'000'000 + 1001;
        TEST_ASSERT_EQUAL_size_t(0U, spin());

        cy_future_destroy(sub);
        TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
        platform_deinit(&platform);
    }
}

/// The heap only has enough room for one session of the publisher, or for one and a part of the other. One has to give
/// way for everything that the other one needs, not only when the publisher restarts but also later. This must not
/// depend on which one appears to be the newer one. Otherwise, the publisher could remain without a subscriber for
/// hours.
void test_api_restart_of_publisher_with_full_heap()
{
    struct scenario_t
    {
        bool         unordered;
        bool         ordered;
        std::uint8_t type; ///< Of the first message of the new session.
        bool         late; ///< The message of the old session arrives after the first one of the new session.
        std::size_t  room; ///< For this many allocations.
    };
    std::vector<scenario_t> scenarios{};
    for (const std::uint8_t type : { header_msg_best_effort, header_msg_reliable }) {
        for (const bool late : { false, true }) {
            for (std::size_t i = 0U; i < 5U; i++) {
                scenarios.push_back({ true, false, type, late, 3U + i }); // The state and two blocks of the log.
                scenarios.push_back({ false, true, type, late, 4U + i }); // One block, the ordering state, a message.
                scenarios.push_back({ true, true, type, late, 4U + i });
            }
        }
    }
    for (const scenario_t& scenario : scenarios) {
        test_platform_t platform{};
        platform_init(&platform);
        cy_test_message_reset_counters();
        std::vector<cy_future_t*> subs{};
        if (scenario.unordered) {
            subs.push_back(cy_subscribe(platform.cy, cy_str("rx/full"), 256U));
        }
        if (scenario.ordered) {
            subs.push_back(cy_subscribe_ordered(platform.cy, cy_str("rx/full"), 256U, 0));
        }
        platform.max_fragments        = guarded_heap_allocated_fragments(&platform.core_heap) + scenario.room;
        const cy_topic_t* const topic = cy_topic_find_by_name(platform.cy, cy_str("rx/full"));
        const auto send = [&](const std::uint8_t type, const std::uint64_t first, const std::uint64_t seqno) {
            platform.now += 1000;
            dispatch_message_in_session(&platform, topic, type, first + seqno, { log_seqno(seqno), 15U, 7U });
            platform.now++;
            TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
        };
        constexpr std::uint64_t restart = UINT64_C(1) << 40U;
        platform.expect_async_errors    = true;
        send(scenario.late ? scenario.type : header_msg_reliable, scenario.late ? restart : 0U, 0U);
        send(scenario.late ? header_msg_reliable : scenario.type, scenario.late ? 0U : restart, 0U);
        for (const std::uint64_t seqno : { 1U, 1000U }) {
            if (scenario.ordered && (seqno > 1U)) { // Would take another block of the log.
                continue;
            }
            platform.expect_async_errors = true;
            for (int i = 0; i < 3; i++) { // The remote retries.
                send(header_msg_reliable, restart, seqno);
            }
            platform.expect_async_errors = false;
            for (std::uint64_t i = 1U; i < 10U; i++) {
                const std::size_t   acks     = platform.unicast_count;
                const std::uint64_t arrivals = cy_arrival_count(subs.front()) + cy_arrival_count(subs.back());
                send(header_msg_reliable, restart, seqno + i);
                TEST_ASSERT_EQUAL_size_t(acks + 1U, platform.unicast_count);
                TEST_ASSERT_EQUAL_UINT64(arrivals + 2U, cy_arrival_count(subs.front()) + cy_arrival_count(subs.back()));
            }
        }
        for (cy_future_t* const sub : subs) {
            cy_future_destroy(sub);
        }
        TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
        platform_deinit(&platform);
    }
}

/// Several ordered subscribers run out of memory at once, but the other session can only give way once.
void test_api_restart_of_publisher_without_memory_for_ordering()
{
    test_platform_t platform{};
    platform_init(&platform);
    cy_test_message_reset_counters();
    std::array<cy_future_t*, 3> subs{};
    for (cy_future_t*& sub : subs) {
        sub = cy_subscribe_ordered(platform.cy, cy_str("rx/full/ordered"), 256U, 0);
        TEST_ASSERT_NOT_NULL(sub);
    }
    const cy_topic_t* const topic     = cy_topic_find_by_name(platform.cy, cy_str("rx/full/ordered"));
    const std::size_t       fragments = guarded_heap_allocated_fragments(&platform.core_heap);
    dispatch_message_in_session(&platform, topic, header_msg_best_effort, 0U, { 0U, 15U, 7U });
    TEST_ASSERT_EQUAL_size_t(fragments + 1U + subs.size(), guarded_heap_allocated_fragments(&platform.core_heap));
    platform.expect_async_errors = true;
    platform.fail_after_n_allocs = 0U;
    dispatch_message_in_session(&platform, topic, header_msg_best_effort, UINT64_C(1) << 40U, { 0U, 15U, 7U });
    TEST_ASSERT_EQUAL_size_t(subs.size(), platform.async_error_count);
    TEST_ASSERT_EQUAL_size_t(fragments, guarded_heap_allocated_fragments(&platform.core_heap));
    platform.fail_after_n_allocs = SIZE_MAX;
    dispatch_message_in_session(&platform, topic, header_msg_best_effort, UINT64_C(1) << 40U, { 0U, 15U, 7U });
    for (cy_future_t* const sub : subs) {
        TEST_ASSERT_EQUAL_UINT64(2U, cy_arrival_count(sub));
        cy_future_destroy(sub);
    }
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    platform_deinit(&platform);
}

extern "C" void on_arrival_destroy(cy_future_t* const future) { cy_future_destroy(future); }

extern "C" void on_arrival_replace(cy_future_t* const future)
{
    auto* const platform = static_cast<test_platform_t*>(cy_future_context(future).ptr[0]);
    auto* const created  = static_cast<cy_future_t**>(cy_future_context(future).ptr[1]);
    cy_future_destroy(future);
    *created = cy_subscribe(platform->cy, cy_str("rx/replace"), 128U);
    TEST_ASSERT_NOT_NULL(*created);
}

/// The message that is held when the publisher restarts makes the application replace the subscriber. The new one
/// receives the first message after the restart.
void test_api_subscriber_replaced_at_restart_of_publisher()
{
    for (const std::uint8_t type : { header_msg_best_effort, header_msg_reliable }) {
        test_platform_t platform{};
        platform_init(&platform);
        cy_test_message_reset_counters();
        cy_future_t*       created = nullptr;
        cy_future_t* const sub     = cy_subscribe_ordered(platform.cy, cy_str("rx/replace"), 256U, 1'000'000);
        TEST_ASSERT_NOT_NULL(sub);
        const cy_topic_t* const topic = cy_topic_find_by_name(platform.cy, cy_str("rx/replace"));
        dispatch_message_in_session(&platform, topic, header_msg_reliable, 0U, { 0U, 0U, 7U });
        cy_message_refcount_dec(cy_arrival_move(sub).message.content);
        cy_future_context_set(sub, cy_user_context_t{ { &platform, static_cast<void*>(&created) } });
        cy_future_callback_set(sub, on_arrival_replace);
        dispatch_message_in_session(&platform, topic, header_msg_reliable, 2U, { 1U, 0U, 7U });
        TEST_ASSERT_NULL(created);
        const std::size_t acks = platform.unicast_count;
        dispatch_message_in_session(&platform, topic, type, UINT64_C(1) << 40U, { 0U, 0U, 7U });
        TEST_ASSERT_NOT_NULL(created);
        TEST_ASSERT_EQUAL_UINT64(1U, cy_arrival_count(created));
        TEST_ASSERT_EQUAL_size_t(acks + ((type == header_msg_reliable) ? 1U : 0U), platform.unicast_count);
        cy_future_destroy(created);
        TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
        platform_deinit(&platform);
    }
}

/// A late message from before a restart causes the delivery of a held message, upon which the application destroys the
/// only subscriber. The held message is accepted, so its retransmissions have to be acknowledged nonetheless.
void test_api_late_message_ends_subscription()
{
    test_platform_t platform{};
    platform_init(&platform);
    cy_test_message_reset_counters();
    cy_future_t* const sub = cy_subscribe_ordered(platform.cy, cy_str("rx/late/end"), 256U, 1'000'000);
    TEST_ASSERT_NOT_NULL(sub);
    const cy_topic_t* const topic = cy_topic_find_by_name(platform.cy, cy_str("rx/late/end"));
    dispatch_message_in_session(&platform, topic, header_msg_reliable, 0U, { 0U, 0U, 7U });
    dispatch_message_in_session(&platform, topic, header_msg_reliable, 2U, { 1U, 0U, 7U });
    TEST_ASSERT_EQUAL_UINT64(1U, cy_arrival_count(sub));
    TEST_ASSERT_EQUAL_size_t(2U, platform.unicast_count);
    cy_message_refcount_dec(cy_arrival_move(sub).message.content);
    cy_future_callback_set(sub, on_arrival_destroy);
    dispatch_message_in_session(&platform, topic, header_msg_reliable, UINT64_C(1) << 40U, { 0U, 0U, 7U });
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    for (const std::uint64_t tag : { 0U, 2U }) {
        dispatch_message_in_session(&platform, topic, header_msg_reliable, tag, { log_seqno(tag), 0U, 7U });
        TEST_ASSERT_EQUAL_UINT8(header_msg_ack, platform.last_unicast.front());
    }
    dispatch_message_in_session(&platform, topic, header_msg_reliable, 3U, { 2U, 0U, 7U });
    TEST_ASSERT_EQUAL_UINT8(header_msg_nack, platform.last_unicast.front());
    platform_deinit(&platform);
}

/// If there is no memory for the state of a restarted publisher, that of its previous session has to be released.
/// Otherwise, the publisher could remain without a subscriber for hours.
void test_api_restart_of_publisher_without_memory()
{
    test_platform_t platform{};
    platform_init(&platform);
    cy_test_message_reset_counters();
    cy_future_t* const sub = cy_subscribe(platform.cy, cy_str("rx/restart/oom"), 256U);
    TEST_ASSERT_NOT_NULL(sub);
    const cy_topic_t* const topic     = cy_topic_find_by_name(platform.cy, cy_str("rx/restart/oom"));
    const std::size_t       fragments = guarded_heap_allocated_fragments(&platform.core_heap);
    for (std::uint64_t i = 0U; i < 10U; i++) { // Each one takes a block.
        dispatch_message_in_session(
          &platform, topic, header_msg_reliable, i * 1024U, { log_seqno(i * 1024U), 15U, 7U });
    }
    TEST_ASSERT_EQUAL_UINT64(10U, cy_arrival_count(sub));
    TEST_ASSERT_TRUE(guarded_heap_allocated_fragments(&platform.core_heap) > (fragments + 5U));

    platform.expect_async_errors = true;
    platform.alloc_counter       = 0U;
    platform.fail_after_n_allocs = 0U;
    for (std::size_t i = 0U; i < 10U; i++) {
        dispatch_message_in_session(&platform, topic, header_msg_reliable, UINT64_C(1) << 40U, { 0U, 0U, 7U });
    }
    TEST_ASSERT_EQUAL_UINT64(10U, cy_arrival_count(sub));
    TEST_ASSERT_EQUAL_size_t(10U, platform.unicast_count);
    TEST_ASSERT_EQUAL_size_t(fragments, guarded_heap_allocated_fragments(&platform.core_heap));
    platform.fail_after_n_allocs = SIZE_MAX;
    dispatch_message_in_session(&platform, topic, header_msg_reliable, UINT64_C(1) << 40U, { 0U, 0U, 7U });
    TEST_ASSERT_EQUAL_UINT64(11U, cy_arrival_count(sub));

    cy_future_destroy(sub);
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    platform_deinit(&platform);
}

/// If there is only enough memory for a part of the state, then nothing is kept. Otherwise, several publishers could
/// hold one part each, so that none of them could ever get the other ones.
void test_api_no_state_without_memory()
{
    struct scenario_t
    {
        cy_us_t      window;
        std::uint8_t type;
        std::size_t  allocations; ///< The log and its block; the ordering state and the slot for the message.
    };
    for (const scenario_t& scenario : { scenario_t{ -1, header_msg_reliable, 2U },
                                        scenario_t{ 1000, header_msg_reliable, 4U },
                                        scenario_t{ 1000, header_msg_best_effort, 3U } }) {
        test_platform_t platform{};
        platform_init(&platform);
        cy_test_message_reset_counters();
        cy_future_t* const sub = (scenario.window < 0)
                                   ? cy_subscribe(platform.cy, cy_str("rx/oom"), 256U)
                                   : cy_subscribe_ordered(platform.cy, cy_str("rx/oom"), 256U, scenario.window);
        TEST_ASSERT_NOT_NULL(sub);
        const cy_topic_t* const topic     = cy_topic_find_by_name(platform.cy, cy_str("rx/oom"));
        const std::size_t       fragments = guarded_heap_allocated_fragments(&platform.core_heap);
        const std::size_t       acks      = (scenario.type == header_msg_reliable) ? 1U : 0U;
        platform.expect_async_errors      = true;
        for (std::size_t i = 0U; i <= scenario.allocations; i++) {
            const bool enough            = i == scenario.allocations;
            platform.alloc_counter       = 0U;
            platform.fail_after_n_allocs = i;
            dispatch_message_in_session(&platform, topic, scenario.type, 1000U, { 3U, 15U, 7U }); // Not the first one.
            TEST_ASSERT_EQUAL_size_t(i, platform.alloc_counter);
            TEST_ASSERT_EQUAL_size_t(fragments + (enough ? scenario.allocations : 0U),
                                     guarded_heap_allocated_fragments(&platform.core_heap));
            TEST_ASSERT_EQUAL_size_t(enough ? acks : 0U, platform.unicast_count);
        }
        platform.fail_after_n_allocs = SIZE_MAX;
        platform.now += 1'000'000;
        TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
        TEST_ASSERT_EQUAL_UINT64(1U, cy_arrival_count(sub));

        cy_future_destroy(sub);
        TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
        platform_deinit(&platform);
    }
}

/// Best-effort messages do not need a state if there are no ordered subscribers, so they leave that of the previous
/// session alone.
void test_api_restart_of_publisher_best_effort()
{
    test_platform_t platform{};
    platform_init(&platform);
    cy_test_message_reset_counters();
    cy_future_t* const sub = cy_subscribe(platform.cy, cy_str("rx/restart/be"), 256U);
    TEST_ASSERT_NOT_NULL(sub);
    const cy_topic_t* const topic     = cy_topic_find_by_name(platform.cy, cy_str("rx/restart/be"));
    const std::size_t       fragments = guarded_heap_allocated_fragments(&platform.core_heap);
    const auto              send_old  = [&] {
        for (std::uint64_t i = 0U; i < 10U; i++) { // Each one takes a block.
            dispatch_message_in_session(
              &platform, topic, header_msg_reliable, i * 1024U, { log_seqno(i * 1024U), 0U, 7U });
        }
    };
    send_old();
    TEST_ASSERT_EQUAL_size_t(fragments + 11U, guarded_heap_allocated_fragments(&platform.core_heap));
    for (std::uint64_t i = 0U; i < 5U; i++) {
        dispatch_message_in_session(
          &platform, topic, header_msg_best_effort, (UINT64_C(1) << 40U) + i, { log_seqno(i), 0U, 7U });
    }
    TEST_ASSERT_EQUAL_UINT64(15U, cy_arrival_count(sub));
    TEST_ASSERT_EQUAL_size_t(fragments + 11U, guarded_heap_allocated_fragments(&platform.core_heap));
    send_old();
    TEST_ASSERT_EQUAL_UINT64(15U, cy_arrival_count(sub));
    TEST_ASSERT_EQUAL_size_t(20U, platform.unicast_count);
    platform.now += 62'000'001;
    for (int i = 0; i < 5; i++) {
        TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    }
    TEST_ASSERT_EQUAL_size_t(fragments, guarded_heap_allocated_fragments(&platform.core_heap));

    cy_future_destroy(sub);
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    platform_deinit(&platform);
}

/// The numbers that are unreachable in practice are not accepted because the tags could no longer be compared.
void test_api_invalid_log_seqno()
{
    for (const std::uint8_t type : { header_msg_best_effort, header_msg_reliable }) {
        test_platform_t platform{};
        platform_init(&platform);
        cy_test_message_reset_counters();
        cy_future_t* const sub = cy_subscribe_ordered(platform.cy, cy_str("rx/invalid"), 256U, 0);
        TEST_ASSERT_NOT_NULL(sub);
        const cy_topic_t* const topic = cy_topic_find_by_name(platform.cy, cy_str("rx/invalid"));
        for (std::uint8_t i = 0U; i < 64U; i++) {
            platform.now++;
            const std::uint64_t arrivals = cy_arrival_count(sub);
            dispatch_message_in_session(&platform, topic, type, UINT64_C(1) << i, { i, 0U, 7U });
            platform.now++;
            TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
            TEST_ASSERT_EQUAL_UINT64(arrivals + ((i <= 48U) ? 1U : 0U), cy_arrival_count(sub));
        }
        cy_future_destroy(sub);
        TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
        platform_deinit(&platform);
    }
}

/// The memory is released when the announced time is over, which is always rounded up, plus the transit time.
/// The latest of all announced times applies.
void test_api_log_expiration()
{
    constexpr cy_us_t lifetime = 60'000'000;
    for (std::uint8_t log_timeout = 0U; log_timeout < 16U; log_timeout++) {
        test_platform_t platform{};
        platform_init(&platform);
        cy_test_message_reset_counters();
        cy_future_t* const sub = cy_subscribe(platform.cy, cy_str("rx/log"), 256U);
        TEST_ASSERT_NOT_NULL(sub);
        const cy_topic_t* const topic = cy_topic_find_by_name(platform.cy, cy_str("rx/log"));
        TEST_ASSERT_NOT_NULL(topic);
        TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
        const std::size_t fragments = guarded_heap_allocated_fragments(&platform.core_heap);

        platform.now = 1'000'000;
        dispatch_message_in_session(&platform, topic, header_msg_reliable, 1U, { 1U, log_timeout, 7U });
        TEST_ASSERT_EQUAL_size_t(1U, platform.unicast_count);
        const cy_us_t expires_at = platform.now + ((INT64_C(2) << log_timeout) * 1'000'000) + lifetime;
        platform.now += 1000;
        dispatch_message_in_session(&platform, topic, header_msg_reliable, 0U, { 0U, 0U, 7U });
        TEST_ASSERT_EQUAL_size_t(2U, platform.unicast_count);
        TEST_ASSERT_EQUAL_UINT64(2U, cy_arrival_count(sub));

        platform.now = expires_at;
        dispatch_message_in_session(&platform, topic, header_msg_best_effort, 2U, { 1U, 0U, 7U }); // Does not matter.
        TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
        TEST_ASSERT_TRUE(guarded_heap_allocated_fragments(&platform.core_heap) > fragments);
        for (int i = 0; i < 10; i++) { // The best-effort message has prolonged the state but not the log.
            platform.now += lifetime / 5;
            TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
            TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
        }
        TEST_ASSERT_EQUAL_size_t(fragments, guarded_heap_allocated_fragments(&platform.core_heap));

        cy_future_destroy(sub);
        TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
        platform_deinit(&platform);
    }
}

// If a message takes several minutes to receive, its state must not expire earlier because of that.
void test_api_remote_states_are_kept_since_the_last_reception()
{
    constexpr cy_us_t lifetime = cy_us_t{ 2 + 60 } * 1'000'000; // The announced time and the longest transit time.
    constexpr cy_us_t duration = 180'000'000;
    constexpr session_fields_t fields = { 3U, 0U, 7U, duration };
    for (const bool ordered : { false, true }) {
        test_platform_t platform{};
        platform_init(&platform);
        cy_test_message_reset_counters();
        cy_future_t* const sub = ordered ? cy_subscribe_ordered(platform.cy, cy_str("rx/slow"), 256U, 0)
                                         : cy_subscribe(platform.cy, cy_str("rx/slow"), 256U);
        TEST_ASSERT_NOT_NULL(sub);
        const cy_topic_t* const topic = cy_topic_find_by_name(platform.cy, cy_str("rx/slow"));
        TEST_ASSERT_NOT_NULL(topic);

        platform.now = duration;
        dispatch_message_in_session(&platform, topic, header_msg_reliable, 12U, fields);
        TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
        TEST_ASSERT_EQUAL_UINT64(1U, cy_arrival_count(sub));
        TEST_ASSERT_EQUAL_size_t(1U, platform.unicast_count);

        // An older message and a duplicate; the former can only be accepted by the subscriber that is not ordered.
        platform.now += lifetime;
        TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
        TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
        dispatch_message_in_session(&platform, topic, header_msg_reliable, 11U, fields);
        TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
        TEST_ASSERT_EQUAL_UINT64(ordered ? 1U : 2U, cy_arrival_count(sub));
        TEST_ASSERT_EQUAL_size_t(ordered ? 1U : 2U, platform.unicast_count);
        dispatch_message_in_session(&platform, topic, header_msg_reliable, 12U, fields);
        TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
        TEST_ASSERT_EQUAL_UINT64(ordered ? 1U : 2U, cy_arrival_count(sub));
        TEST_ASSERT_EQUAL_size_t(ordered ? 2U : 3U, platform.unicast_count);

        cy_future_destroy(sub);
        TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
        platform_deinit(&platform);
    }
}

/// Best-effort messages prolong the state like any others, so an ordered subscriber does not forget what is the newest
/// message that it has delivered.
void test_api_best_effort_messages_prolong_the_state()
{
    for (const std::uint8_t type : { header_msg_best_effort, header_msg_reliable }) {
        test_platform_t platform{};
        platform_init(&platform);
        cy_test_message_reset_counters();
        cy_future_t* const sub = cy_subscribe_ordered(platform.cy, cy_str("rx/prolong"), 256U, 0);
        TEST_ASSERT_NOT_NULL(sub);
        const cy_topic_t* const topic  = cy_topic_find_by_name(platform.cy, cy_str("rx/prolong"));
        const auto              accept = [&](const cy_us_t now, const std::uint64_t tag, const std::uint8_t kind) {
            platform.now = now;
            dispatch_message_in_session(&platform, topic, kind, tag, { 3U, 9U, 7U }); // Announces at least 512 seconds.
            TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
            return cy_arrival_count(sub);
        };
        TEST_ASSERT_EQUAL_UINT64(1U, accept(1'000'000, 10U, type));
        TEST_ASSERT_EQUAL_UINT64(2U, accept(900'000'000, 12U, header_msg_best_effort));
        TEST_ASSERT_EQUAL_UINT64(2U, accept(1'200'000'000, 11U, type));
        TEST_ASSERT_EQUAL_UINT64(3U, accept(1'200'000'000, 13U, type));

        cy_future_destroy(sub);
        TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
        platform_deinit(&platform);
    }
}

/// The state is kept until the end of the announced time, plus the longest transit time, plus the longest reordering
/// window. As long as it exists, the messages that are older than the last one are refused.
void test_api_ordered_state_expiration()
{
    constexpr cy_us_t second = 1'000'000;
    struct scenario_t
    {
        std::uint8_t           type;
        std::array<cy_us_t, 2> windows; ///< In the order of creation.
    };
    static constexpr std::array<scenario_t, 6> scenarios = { {
      { header_msg_best_effort, { 0, 0 } },
      { header_msg_best_effort, { 0, 100 * second } },
      { header_msg_best_effort, { 1000 * second, 0 } },
      { header_msg_reliable, { 0, 0 } },
      { header_msg_reliable, { 0, 1000 * second } },
      { header_msg_reliable, { 100 * second, 0 } },
    } };
    for (const scenario_t& scenario : scenarios) {
        const cy_us_t window = std::max(scenario.windows.front(), scenario.windows.back());
        for (const bool expired : { false, true }) {
            test_platform_t platform{};
            platform_init(&platform);
            cy_test_message_reset_counters();
            std::array<cy_future_t*, 2> subs{};
            for (std::size_t i = 0U; i < subs.size(); i++) {
                subs.at(i) = cy_subscribe_ordered(platform.cy, cy_str("rx/window"), 256U, scenario.windows.at(i));
                TEST_ASSERT_NOT_NULL(subs.at(i));
            }
            const auto check = [&](const std::uint64_t arrivals) {
                platform.now += window + 1; // Nothing is held anymore.
                TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
                for (const cy_future_t* const sub : subs) {
                    TEST_ASSERT_EQUAL_UINT64(arrivals, cy_arrival_count(sub));
                }
            };
            const cy_topic_t* const topic = cy_topic_find_by_name(platform.cy, cy_str("rx/window"));
            platform.now                  = second;
            dispatch_message_in_session(&platform, topic, scenario.type, 12U, { 3U, 0U, 7U });
            check(1U);
            platform.now = second + ((2 + 60) * second) + window + (expired ? 1 : 0);
            dispatch_message_in_session(&platform, topic, scenario.type, 11U, { 3U, 0U, 7U });
            check(expired ? 2U : 1U);

            for (cy_future_t* const sub : subs) {
                cy_future_destroy(sub);
            }
            TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
            platform_deinit(&platform);
        }
    }
}

/// When an ordered subscriber is disposed while it has interned (not yet ejected) messages, the deferred destruction
/// drops all buffered messages silently. No callback should run and the retained message must be released.
void test_api_ordered_disposed_subscriber_drops_interned_messages()
{
    test_platform_t platform{};
    platform_init(&platform);
    cy_test_message_reset_counters();

    platform.now = 100;
    // Use a long reordering window so messages stay interned until we explicitly destroy the subscriber.
    cy_future_t* const sub = cy_subscribe_ordered(platform.cy, cy_str("rx/ord/disposed"), 256U, 5'000'000);
    TEST_ASSERT_NOT_NULL(sub);

    arrival_capture_t capture{};
    cy_user_context_t context = CY_USER_CONTEXT_EMPTY;
    context.ptr[0]            = &capture;
    cy_future_context_set(sub, context);
    cy_future_callback_set(sub, on_arrival_capture_rx);
    cy_subscriber_timeout_set(sub, 1000); // Must not be restarted by the messages that are dropped.

    const cy_topic_t* const topic = cy_topic_find_by_name(platform.cy, cy_str("rx/ord/disposed"));
    TEST_ASSERT_NOT_NULL(topic);

    // The first message from a new remote is held because we don't know if there are older ones.
    dispatch_message(&platform, topic, header_msg_best_effort, UINT64_C(100), UINT64_C(0xF1), 110, 0xA1U);
    TEST_ASSERT_EQUAL_size_t(0U, capture.count); // Interned (first message triggers resequence).
    assert_message_counters(0U, 1U);

    // Dispose the subscriber while tag=100 is still interned.
    cy_future_destroy(sub);
    assert_message_counters(0U, 1U);

    // Spin triggers subscriber_destroy, which must drop the interned message without notifying the application.
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    TEST_ASSERT_EQUAL_size_t(0U, capture.count);
    assert_message_counters(1U, 0U);
    platform.now += 1'000'000;
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    TEST_ASSERT_EQUAL_size_t(0U, capture.count);

    platform_deinit(&platform);
}

/// When a large tag gap exceeds the reordering capacity, the subscriber only waits for the most recent messages.
void test_api_ordered_resequencing_on_large_tag_gap()
{
    test_platform_t platform{};
    platform_init(&platform);
    cy_test_message_reset_counters();

    platform.now = 100;
    arrival_capture_t  capture{};
    cy_future_t* const sub = cy_subscribe_ordered(platform.cy, cy_str("rx/ord/reseq"), 256U, 10);
    TEST_ASSERT_NOT_NULL(sub);
    cy_user_context_t context = CY_USER_CONTEXT_EMPTY;
    context.ptr[0]            = &capture;
    cy_future_context_set(sub, context);
    cy_future_callback_set(sub, on_arrival_capture_rx);

    const cy_topic_t* const topic = cy_topic_find_by_name(platform.cy, cy_str("rx/ord/reseq"));
    TEST_ASSERT_NOT_NULL(topic);

    // The first message is interned because there may be older ones.
    dispatch_message(&platform, topic, header_msg_best_effort, UINT64_C(100), UINT64_C(0xF2), 110, 0xB1U);
    TEST_ASSERT_EQUAL_size_t(0U, capture.count); // Interned.

    // Let the reordering window expire to eject the first message.
    platform.now = 200;
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    TEST_ASSERT_EQUAL_size_t(1U, capture.count); // tag=100 ejected on timeout.

    // Now the last tag is 100, so 1000 is too far ahead.
    dispatch_message(&platform, topic, header_msg_best_effort, UINT64_C(1000), UINT64_C(0xF2), 210, 0xB2U);
    TEST_ASSERT_EQUAL_size_t(1U, capture.count); // Interned after resequence, not ejected yet.

    // Let the reordering window expire again to eject.
    platform.now = 500;
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    TEST_ASSERT_EQUAL_size_t(2U, capture.count); // tag=1000 ejected on timeout.

    cy_future_destroy(sub);
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    TEST_ASSERT_EQUAL_size_t(0U, cy_test_message_live_count());

    platform_deinit(&platform);
}

/// OOM during reordering slot allocation.
/// When mem_alloc_zero fails for the reordering_slot_t, the message is dropped and an async error is reported.
void test_api_ordered_reordering_slot_alloc_oom()
{
    test_platform_t platform{};
    platform_init(&platform);
    cy_test_message_reset_counters();
    platform.expect_async_errors = true;

    platform.now = 100;
    arrival_capture_t  capture{};
    cy_future_t* const sub = cy_subscribe_ordered(platform.cy, cy_str("rx/ord/slotoom"), 256U, 10);
    TEST_ASSERT_NOT_NULL(sub);
    cy_user_context_t context = CY_USER_CONTEXT_EMPTY;
    context.ptr[0]            = &capture;
    cy_future_context_set(sub, context);
    cy_future_callback_set(sub, on_arrival_capture_rx);

    const cy_topic_t* const topic = cy_topic_find_by_name(platform.cy, cy_str("rx/ord/slotoom"));
    TEST_ASSERT_NOT_NULL(topic);

    // The first message is interned because there may be older ones.
    dispatch_message(&platform, topic, header_msg_best_effort, UINT64_C(100), UINT64_C(0xF3), 110, 0xC1U);
    TEST_ASSERT_EQUAL_size_t(0U, capture.count); // Interned.

    // Let the reordering window expire to eject the first message and establish a clean state.
    platform.now = 200;
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    TEST_ASSERT_EQUAL_size_t(1U, capture.count); // tag=100 ejected on timeout.

    // Now fail all subsequent allocations and send tag=102, which needs a new slot because 101 is missing.
    platform.alloc_counter       = 0U;
    platform.fail_after_n_allocs = 0U;
    dispatch_message(&platform, topic, header_msg_best_effort, UINT64_C(102), UINT64_C(0xF3), 210, 0xC3U);
    TEST_ASSERT_EQUAL_size_t(1U, capture.count); // Not delivered (OOM).
    TEST_ASSERT_EQUAL_size_t(1U, platform.async_error_count);
    TEST_ASSERT_EQUAL_INT(CY_ERR_MEMORY, cy_future_error(sub));
    platform.fail_after_n_allocs = SIZE_MAX; // Re-enable allocator.

    // Send tag=101 (immediate eject).
    dispatch_message(&platform, topic, header_msg_best_effort, UINT64_C(101), UINT64_C(0xF3), 220, 0xC2U);
    TEST_ASSERT_EQUAL_size_t(2U, capture.count); // Ejected immediately.

    cy_future_destroy(sub);
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    TEST_ASSERT_EQUAL_size_t(0U, cy_test_message_live_count());

    platform_deinit(&platform);
}

/// Duplicate message in the reordering interned set.
/// When the same out-of-order tag is delivered twice before ejection, the second is detected as duplicate.
void test_api_ordered_reordering_duplicate_interned()
{
    test_platform_t platform{};
    platform_init(&platform);
    cy_test_message_reset_counters();

    platform.now = 100;
    arrival_capture_t  capture{};
    cy_future_t* const sub = cy_subscribe_ordered(platform.cy, cy_str("rx/ord/dupintern"), 256U, 10);
    TEST_ASSERT_NOT_NULL(sub);
    cy_user_context_t context = CY_USER_CONTEXT_EMPTY;
    context.ptr[0]            = &capture;
    cy_future_context_set(sub, context);
    cy_future_callback_set(sub, on_arrival_capture_rx);

    const cy_topic_t* const topic = cy_topic_find_by_name(platform.cy, cy_str("rx/ord/dupintern"));
    TEST_ASSERT_NOT_NULL(topic);

    // The first message is interned because there may be older ones.
    dispatch_message(&platform, topic, header_msg_best_effort, UINT64_C(100), UINT64_C(0xF4), 110, 0xD1U);
    TEST_ASSERT_EQUAL_size_t(0U, capture.count); // Interned.

    // Let the reordering window expire to eject and establish state.
    platform.now = 200;
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    TEST_ASSERT_EQUAL_size_t(1U, capture.count); // tag=100 ejected on timeout.

    // Send tag=102, which is not the next expected one. Gets interned.
    dispatch_message(&platform, topic, header_msg_best_effort, UINT64_C(102), UINT64_C(0xF4), 210, 0xD3U);
    TEST_ASSERT_EQUAL_size_t(1U, capture.count); // Interned.

    // Send tag=102 again (duplicate in interned set).
    dispatch_message(&platform, topic, header_msg_best_effort, UINT64_C(102), UINT64_C(0xF4), 220, 0xD3U);
    TEST_ASSERT_EQUAL_size_t(1U, capture.count); // Duplicate dropped, no new delivery.

    // Send tag=101 to close the gap and eject tag=101 + interned tag=102.
    dispatch_message(&platform, topic, header_msg_best_effort, UINT64_C(101), UINT64_C(0xF4), 230, 0xD2U);
    TEST_ASSERT_EQUAL_size_t(3U, capture.count); // tag=101 ejected + tag=102 ejected from intern.

    cy_future_destroy(sub);
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    TEST_ASSERT_EQUAL_size_t(0U, cy_test_message_live_count());

    platform_deinit(&platform);
}

/// H2 regression: topics created locally AFTER a matching pattern subscription (via cy_advertise or a verbatim
/// cy_subscribe) must couple to the pre-existing pattern roots and deliver, exactly like gossip-learned topics.
void test_api_pattern_subscriber_hears_later_local_topics()
{
    test_platform_t platform{};
    platform_init(&platform);
    cy_test_message_reset_counters();

    cy_future_t* const pat = cy_subscribe(platform.cy, cy_str("rx/h2/*"), 256U);
    TEST_ASSERT_NOT_NULL(pat);

    // Topic created by a local advertisement: substitutions are recorded and remote traffic is delivered.
    cy_publisher_t* const pub = cy_advertise(platform.cy, cy_str("rx/h2/adv"));
    TEST_ASSERT_NOT_NULL(pub);
    const cy_topic_t* const topic_adv = cy_publisher_topic(pub);
    TEST_ASSERT_NOT_NULL(topic_adv);
    const cy_substitution_set_t subs = cy_subscriber_substitutions(pat, topic_adv);
    TEST_ASSERT_EQUAL_size_t(1U, subs.count);
    TEST_ASSERT_NOT_NULL(subs.substitutions);
    TEST_ASSERT_EQUAL_size_t(0U, subs.substitutions[0].ordinal);
    TEST_ASSERT_EQUAL_size_t(3U, subs.substitutions[0].str.len);
    TEST_ASSERT_EQUAL_MEMORY("adv", subs.substitutions[0].str.str, 3U);
    dispatch_message(&platform, topic_adv, header_msg_best_effort, UINT64_C(0x501), UINT64_C(0xE1), 100, 0x11U);
    TEST_ASSERT_EQUAL_UINT64(1U, cy_arrival_count(pat));

    // Topic created by a later verbatim subscription: both subscribers hear each message exactly once.
    cy_future_t* const verb = cy_subscribe(platform.cy, cy_str("rx/h2/verb"), 64U);
    TEST_ASSERT_NOT_NULL(verb);
    const cy_topic_t* const topic_verb = cy_topic_find_by_name(platform.cy, cy_str("rx/h2/verb"));
    TEST_ASSERT_NOT_NULL(topic_verb);
    dispatch_message(&platform, topic_verb, header_msg_best_effort, UINT64_C(0x502), UINT64_C(0xE1), 110, 0x22U);
    TEST_ASSERT_EQUAL_UINT64(2U, cy_arrival_count(pat));
    TEST_ASSERT_EQUAL_UINT64(1U, cy_arrival_count(verb));
    dispatch_message(&platform, topic_verb, header_msg_best_effort, UINT64_C(0x503), UINT64_C(0xE1), 120, 0x33U);
    TEST_ASSERT_EQUAL_UINT64(3U, cy_arrival_count(pat));
    TEST_ASSERT_EQUAL_UINT64(2U, cy_arrival_count(verb));

    cy_unadvertise(pub);
    cy_future_destroy(pat);
    cy_future_destroy(verb);
    TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_once(platform.cy));
    platform_deinit(&platform);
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
    RUN_TEST(test_api_malformed_header_drops_message);
    RUN_TEST(test_api_inline_msg_ignores_reserved_bits);
    RUN_TEST(test_api_inline_msg_rejects_invalid_lage);
    RUN_TEST(test_api_inline_msg_accepts_pinned_evictions_with_in_range_lage);
    RUN_TEST(test_api_inline_msg_rejects_multicast_subject_mismatch);
    RUN_TEST(test_api_inline_msg_unicast_skips_subject_consistency_check);
    RUN_TEST(test_api_inline_msg_unknown_topic_collision_path_smoke);
    RUN_TEST(test_api_reliable_duplicate_acked_once_to_application);
    RUN_TEST(test_api_reliable_slow_message_is_acked_in_time);
    RUN_TEST(test_api_ordered_subscriber_timeout_flush);
    RUN_TEST(test_api_unsubscribe_from_own_callback_is_deferred_and_safe);
    RUN_TEST(test_api_unsubscribe_effect_is_applied_on_spin);
    RUN_TEST(test_api_subscriber_destroy_releases_pending_arrival_without_double_free);
    RUN_TEST(test_api_subscriber_move_demotes_done_unless_liveness);
    RUN_TEST(test_api_subscriber_borrow_is_nondestructive);
    RUN_TEST(test_api_subscriber_overwrite_latest_wins_and_count);
    RUN_TEST(test_api_subscriber_arrival_count_excludes_reliable_duplicates);
    RUN_TEST(test_api_subscriber_timeout_set_resets_and_disables_liveness);
    RUN_TEST(test_api_subscriber_liveness_is_counted_from_delivery);
    RUN_TEST(test_api_subscriber_ordered_liveness_can_fire_with_interned_messages);
    RUN_TEST(test_api_subscriber_name_and_type_checks);
    RUN_TEST(test_api_subscriber_wrappers_reject_wrong_future_and_null);
    RUN_TEST(test_api_subscriber_substitutions_contract);
    RUN_TEST(test_api_subscriber_liveness_error_clears_on_arrival);
    RUN_TEST(test_api_subscriber_callback_set_after_completion_invokes_immediately);
    RUN_TEST(test_api_multicast_msg_ignores_reserved_bits);
    RUN_TEST(test_api_gossip_rejects_invalid_lage);
    RUN_TEST(test_api_disposed_subscriber_skipped_on_message);
    RUN_TEST(test_api_reliable_finished_is_refused);
    RUN_TEST(test_api_log_expiration);
    RUN_TEST(test_api_log_expiration_without_subscribers);
    RUN_TEST(test_api_message_nack_conditions);
    RUN_TEST(test_api_ordered_subscriber_created_in_callback);
    RUN_TEST(test_api_ordered_subscriber_created_in_callback_oom);
    RUN_TEST(test_api_late_message_from_before_restart);
    RUN_TEST(test_api_memory_of_restarting_publisher);
    RUN_TEST(test_api_subscriber_replaced_at_restart_of_publisher);
    RUN_TEST(test_api_late_message_ends_subscription);
    RUN_TEST(test_api_restart_of_publisher_with_full_heap);
    RUN_TEST(test_api_restart_of_publisher_without_memory_for_ordering);
    RUN_TEST(test_api_restart_of_publisher_without_memory);
    RUN_TEST(test_api_no_state_without_memory);
    RUN_TEST(test_api_restart_of_publisher_best_effort);
    RUN_TEST(test_api_invalid_log_seqno);
    RUN_TEST(test_api_remote_states_are_kept_since_the_last_reception);
    RUN_TEST(test_api_best_effort_messages_prolong_the_state);
    RUN_TEST(test_api_ordered_state_expiration);
    RUN_TEST(test_api_ordered_disposed_subscriber_drops_interned_messages);
    RUN_TEST(test_api_ordered_resequencing_on_large_tag_gap);
    RUN_TEST(test_api_ordered_reordering_slot_alloc_oom);
    RUN_TEST(test_api_ordered_reordering_duplicate_interned);
    RUN_TEST(test_api_pattern_subscriber_hears_later_local_topics);
    return UNITY_END();
}
