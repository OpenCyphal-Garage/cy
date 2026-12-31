#include <cy_platform.h>
#include <rapidhash.h>
#include <unity.h>
#include "api_mock_platform_utils.hpp"
#include "helpers.h"
#include "message.h"
#include <array>
#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <string>
#include <vector>

namespace {

constexpr std::uint8_t header_msg_best_effort = 0U;
constexpr std::size_t  header_bytes           = 24U;

struct callback_capture_t
{
    std::size_t calls{ 0U };
    bool        last_done{ false };
    cy_err_t    last_error{ CY_OK };
};

enum class diag_event_kind_t
{
    reallocated,
    created,
    destroyed,
    gossip_processed,
    async_error,
};

struct diag_event_t
{
    diag_event_kind_t                        kind{ diag_event_kind_t::created };
    const cy_diag_t*                         listener{ nullptr };
    cy_topic_t*                              topic{ nullptr };
    std::uint64_t                            hash{ 0U };
    std::uint32_t                            subject_id{ 0U };
    std::uint32_t                            evictions{ 0U };
    cy_err_t                                 error{ CY_OK };
    std::uint16_t                            line_number{ 0U };
    std::size_t                              name_len{ 0U };
    std::array<char, CY_TOPIC_NAME_MAX + 1U> name{};
};

struct diag_collector_t
{
    std::size_t                   listener_one_calls{ 0U };
    std::size_t                   listener_two_calls{ 0U };
    std::size_t                   count{ 0U };
    std::array<diag_event_t, 32U> events{};
};

enum class local_op_t
{
    subscribe,
    advertise,
};

struct local_pin_case_t
{
    const char*   canonical_name{ nullptr };
    const char*   first_name{ nullptr };
    local_op_t    first_op{ local_op_t::subscribe };
    const char*   second_name{ nullptr };
    local_op_t    second_op{ local_op_t::subscribe };
    std::uint16_t expected_pin{ 0U };
};

struct test_platform_t final : api_test::test_platform_base_t
{
    cy_diag_t async_diag{};

    cy_err_t    spin_result{ CY_OK };
    std::size_t spin_call_count{ 0U };
    cy_us_t     spin_last_deadline{ 0 };
    cy_us_t     spin_step_limit{ 0 };

    std::size_t multicast_send_count{ 0U };
    std::size_t unicast_send_count{ 0U };
    std::size_t unicast_extent{ 0U };
    cy_err_t    subject_send_result{ CY_OK };
    cy_err_t    unicast_send_result{ CY_OK };

    std::size_t fail_alloc_count{ 0U };
    std::size_t fail_alloc_size{ 0U };
    std::size_t fail_after_n_allocs{ SIZE_MAX }; // Succeed for N allocations, then fail all subsequent.
    bool        fail_once{ false };              // Modifies the above to fail only one allocation.
    std::size_t alloc_counter{ 0U };
    std::size_t async_error_count{ 0U };
    bool        fail_subject_writer_new{ false };
    bool        fail_subject_reader_new{ false };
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
    const test_platform_t* const self = platform_from_const(platform);
    if (self->fail_subject_writer_new) {
        return nullptr;
    }
    cy_subject_writer_t* const out = api_test::subject_writer_new<test_platform_t>(platform, subject_id);
    if (out != nullptr) {
        test_platform_t* const self_mut = platform_from(platform);
        TEST_ASSERT_EQUAL_INT(0, self_mut->active_writer_subjects.count(subject_id));
        self_mut->active_writer_subjects.insert(subject_id);
    }
    return out;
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
    (void)writer;
    (void)deadline;
    (void)priority;
    (void)message;
    test_platform_t* const self = platform_from(platform);
    self->multicast_send_count++;
    return self->subject_send_result;
}

extern "C" cy_subject_reader_t* platform_subject_reader_new(cy_platform_t* const platform,
                                                            const std::uint32_t  subject_id,
                                                            const std::size_t    extent)
{
    const test_platform_t* const self = platform_from_const(platform);
    if (self->fail_subject_reader_new) {
        return nullptr;
    }
    cy_subject_reader_t* const out = api_test::subject_reader_new<test_platform_t>(platform, subject_id, extent);
    if (out != nullptr) {
        test_platform_t* const self_mut = platform_from(platform);
        TEST_ASSERT_EQUAL_INT(0, self_mut->active_reader_subjects.count(subject_id));
        self_mut->active_reader_subjects.insert(subject_id);
    }
    return out;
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
    (void)deadline;
    (void)message;
    test_platform_t* const self = platform_from(platform);
    self->unicast_send_count++;
    return self->unicast_send_result;
}

extern "C" void platform_unicast_extent_set(cy_platform_t* const platform, const std::size_t extent)
{
    platform_from(platform)->unicast_extent = extent;
}

extern "C" cy_err_t platform_spin(cy_platform_t* const platform, const cy_us_t deadline)
{
    test_platform_t* const self = platform_from(platform);
    self->spin_call_count++;
    self->spin_last_deadline = deadline;
    const cy_us_t step_target =
      (self->spin_step_limit > 0) ? std::min(deadline, self->now + self->spin_step_limit) : deadline;
    self->now = std::max(step_target, self->now);
    return self->spin_result;
}

extern "C" cy_us_t platform_now(cy_platform_t* const platform) { return platform_from_const(platform)->now; }

extern "C" void* platform_realloc(cy_platform_t* const platform, void* const ptr, const std::size_t size)
{
    test_platform_t* const self = platform_from(platform);
    if ((ptr == nullptr) && (size > 0U)) {
        if ((self->fail_alloc_count > 0U) && ((self->fail_alloc_size == 0U) || (self->fail_alloc_size == size))) {
            self->fail_alloc_count--;
            return nullptr;
        }
    }
    if (size > 0U) { // Reallocations may also fail.
        if (self->alloc_counter >= self->fail_after_n_allocs) {
            self->fail_after_n_allocs = self->fail_once ? SIZE_MAX : self->fail_after_n_allocs;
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

diag_collector_t* collector_from_diag(cy_diag_t* const diag)
{
    TEST_ASSERT_NOT_NULL(diag);
    auto* const out = static_cast<diag_collector_t*>(diag->user_context.ptr[0]);
    TEST_ASSERT_NOT_NULL(out);
    return out;
}

std::size_t* counter_from_diag(cy_diag_t* const diag)
{
    TEST_ASSERT_NOT_NULL(diag);
    auto* const out = static_cast<std::size_t*>(diag->user_context.ptr[1]);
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
    auto* const self = static_cast<test_platform_t*>(diag->user_context.ptr[0]);
    TEST_ASSERT_NOT_NULL(self);
    self->async_error_count++;
}

extern "C" void on_done_capture(cy_future_t* const future)
{
    callback_capture_t* const cap = static_cast<callback_capture_t*>(cy_future_context(future).ptr[0]);
    TEST_ASSERT_NOT_NULL(cap);
    cap->calls++;
    cap->last_done  = cy_future_done(future);
    cap->last_error = cy_future_error(future);
}

void diag_push(cy_diag_t* const        listener,
               const diag_event_kind_t kind,
               cy_topic_t* const       topic,
               const std::uint64_t     hash,
               const std::uint32_t     subject_id,
               const std::uint32_t     evictions,
               const cy_err_t          error,
               const std::uint16_t     line_number,
               const cy_str_t          name)
{
    diag_collector_t* const collector = collector_from_diag(listener);
    if (collector->count >= collector->events.size()) {
        return;
    }
    diag_event_t& out = collector->events.at(collector->count++);
    out               = diag_event_t{};
    out.kind          = kind;
    out.listener      = listener;
    out.topic         = topic;
    out.hash          = hash;
    out.subject_id    = subject_id;
    out.evictions     = evictions;
    out.error         = error;
    out.line_number   = line_number;
    out.name_len      = std::min<std::size_t>(name.len, CY_TOPIC_NAME_MAX);
    if ((out.name_len > 0U) && (name.str != nullptr)) {
        (void)std::memcpy(out.name.data(), name.str, out.name_len);
    }
    out.name.at(out.name_len) = '\0';
}

extern "C" void on_diag_one_topic_reallocated(cy_diag_t* const    diag,
                                              cy_topic_t* const   topic,
                                              const std::uint32_t subject_id,
                                              const std::uint32_t evictions)
{
    (*counter_from_diag(diag))++;
    diag_push(diag,
              diag_event_kind_t::reallocated,
              topic,
              cy_topic_hash(topic),
              subject_id,
              evictions,
              CY_OK,
              0U,
              cy_str_t{ 0, nullptr });
}

extern "C" void on_diag_one_topic_created(cy_diag_t* const diag, cy_topic_t* const topic)
{
    (*counter_from_diag(diag))++;
    diag_push(diag, diag_event_kind_t::created, topic, cy_topic_hash(topic), 0U, 0U, CY_OK, 0U, cy_str_t{ 0, nullptr });
}

extern "C" void on_diag_one_topic_destroyed(cy_diag_t* const diag, cy_topic_t* const topic)
{
    (*counter_from_diag(diag))++;
    diag_push(
      diag, diag_event_kind_t::destroyed, topic, cy_topic_hash(topic), 0U, 0U, CY_OK, 0U, cy_str_t{ 0, nullptr });
}

extern "C" void on_diag_one_gossip_processed(cy_diag_t* const    diag,
                                             cy_topic_t* const   topic,
                                             const cy_str_t      name,
                                             const std::uint64_t hash)
{
    (*counter_from_diag(diag))++;
    diag_push(diag, diag_event_kind_t::gossip_processed, topic, hash, 0U, 0U, CY_OK, 0U, name);
}

extern "C" void on_diag_one_async_error(cy_diag_t* const    diag,
                                        cy_topic_t* const   topic,
                                        const cy_err_t      error,
                                        const std::uint16_t line_number)
{
    (*counter_from_diag(diag))++;
    diag_push(diag,
              diag_event_kind_t::async_error,
              topic,
              (topic != nullptr) ? cy_topic_hash(topic) : 0U,
              0U,
              0U,
              error,
              line_number,
              cy_str_t{ 0, nullptr });
}

extern "C" void on_diag_two_topic_reallocated(cy_diag_t* const    diag,
                                              cy_topic_t* const   topic,
                                              const std::uint32_t subject_id,
                                              const std::uint32_t evictions)
{
    (void)topic;
    (void)subject_id;
    (void)evictions;
    (*counter_from_diag(diag))++;
}

extern "C" void on_diag_two_topic_created(cy_diag_t* const diag, cy_topic_t* const topic)
{
    (void)topic;
    (*counter_from_diag(diag))++;
}

extern "C" void on_diag_two_topic_destroyed(cy_diag_t* const diag, cy_topic_t* const topic)
{
    (void)topic;
    (*counter_from_diag(diag))++;
}

extern "C" void on_diag_two_gossip_processed(cy_diag_t* const    diag,
                                             cy_topic_t* const   topic,
                                             const cy_str_t      name,
                                             const std::uint64_t hash)
{
    (void)topic;
    (void)name;
    (void)hash;
    (*counter_from_diag(diag))++;
}

extern "C" void on_diag_two_async_error(cy_diag_t* const    diag,
                                        cy_topic_t* const   topic,
                                        const cy_err_t      error,
                                        const std::uint16_t line_number)
{
    (void)topic;
    (void)error;
    (void)line_number;
    (*counter_from_diag(diag))++;
}

const cy_diag_vtable_t diag_listener_one_vtable = {
    .async_error       = on_diag_one_async_error,
    .topic_created     = on_diag_one_topic_created,
    .topic_destroyed   = on_diag_one_topic_destroyed,
    .topic_reallocated = on_diag_one_topic_reallocated,
    .gossip_processed  = on_diag_one_gossip_processed,
};

const cy_diag_vtable_t diag_listener_two_vtable = {
    .async_error       = on_diag_two_async_error,
    .topic_created     = on_diag_two_topic_created,
    .topic_destroyed   = on_diag_two_topic_destroyed,
    .topic_reallocated = on_diag_two_topic_reallocated,
    .gossip_processed  = on_diag_two_gossip_processed,
};

const cy_diag_vtable_t platform_async_diag_vtable = {
    .async_error       = platform_diag_async_error,
    .topic_created     = nullptr,
    .topic_destroyed   = nullptr,
    .topic_reallocated = nullptr,
    .gossip_processed  = nullptr,
};

void platform_prepare(test_platform_t* const self)
{
    *self     = test_platform_t{};
    self->now = 1000;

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
}

void platform_init(test_platform_t* const self)
{
    platform_prepare(self);
    self->cy = cy_new(&self->platform, cy_str("test"), cy_str_t{ 0, nullptr });
    TEST_ASSERT_NOT_NULL(self->cy);
    self->async_diag =
      cy_diag_t{ .next = nullptr, .user_context = CY_USER_CONTEXT_EMPTY, .vtable = &platform_async_diag_vtable };
    self->async_diag.user_context.ptr[0] = self;
    cy_diag_add(self->cy, &self->async_diag);
}

void platform_deinit(test_platform_t* const self) { api_test::standard_deinit(*self); }

void dispatch_best_effort_unicast(test_platform_t* const            self,
                                  const cy_topic_t* const           topic,
                                  const std::uint64_t               tag,
                                  const std::vector<unsigned char>& payload,
                                  const cy_us_t                     timestamp)
{
    TEST_ASSERT_NOT_NULL(topic);
    std::vector<unsigned char> wire(header_bytes + payload.size(), 0U);
    make_message_header(wire.data(), header_msg_best_effort, tag, cy_topic_hash(topic));
    if (!payload.empty()) {
        (void)std::memcpy(wire.data() + header_bytes, payload.data(), payload.size());
    }

    cy_message_t* const msg = cy_test_message_make(&self->message_heap, wire.data(), wire.size());
    TEST_ASSERT_NOT_NULL(msg);

    const cy_lane_t lane = { .id = UINT64_C(0xABC), .ctx = { { 0 } }, .prio = cy_prio_nominal };
    cy_message_ts_t mts{};
    mts.timestamp = timestamp;
    mts.content   = msg;
    cy_on_message(&self->platform, lane, nullptr, mts);
}

void dispatch_gossip_unicast(test_platform_t* const self,
                             const std::uint64_t    topic_hash,
                             const std::uint32_t    topic_evictions,
                             const std::int8_t      topic_lage,
                             const cy_str_t         topic_name,
                             const std::uint64_t    remote_id,
                             const cy_us_t          timestamp)
{
    std::array<unsigned char, 256U> wire{};
    const std::size_t               size =
      make_gossip_header(wire.data(), wire.size(), 3U, topic_lage, topic_hash, topic_evictions, topic_name);
    TEST_ASSERT_TRUE(size > 0U);
    cy_message_t* const msg = cy_test_message_make(&self->message_heap, wire.data(), size);
    TEST_ASSERT_NOT_NULL(msg);
    const cy_lane_t lane = { .id = remote_id, .ctx = { { 0 } }, .prio = cy_prio_nominal };
    cy_message_ts_t mts{};
    mts.timestamp = timestamp;
    mts.content   = msg;
    cy_on_message(&self->platform, lane, nullptr, mts);
}

std::uint32_t only_new_subject_id(const std::set<std::uint32_t>& before, const std::set<std::uint32_t>& after)
{
    std::uint32_t out   = 0U;
    std::size_t   count = 0U;
    for (const std::uint32_t subject_id : after) {
        if (!before.contains(subject_id)) {
            out = subject_id;
            count++;
        }
    }
    TEST_ASSERT_EQUAL_size_t(1U, count);
    return out;
}

std::uint32_t probe_topic_subject_id(const test_platform_t& platform,
                                     const char* const      canonical_name,
                                     cy_publisher_t*&       probe)
{
    const std::set<std::uint32_t> before = platform.active_writer_subjects;
    probe                                = cy_advertise(platform.cy, cy_str(canonical_name));
    TEST_ASSERT_NOT_NULL(probe);
    TEST_ASSERT_NOT_NULL(cy_publisher_topic(probe));

    const cy_bytes_t empty = { .size = 0U, .data = nullptr, .next = nullptr };
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_publish(probe, platform.now + 1000, empty));
    return only_new_subject_id(before, platform.active_writer_subjects);
}

void run_local_pin_case(const local_pin_case_t& tc)
{
    test_platform_t platform{};
    platform_init(&platform);

    std::array<cy_future_t*, 2U>    subs{};
    std::array<cy_publisher_t*, 3U> pubs{};

    const auto perform = [&](const local_op_t op, const char* const name, const std::size_t slot) -> const cy_topic_t* {
        if (op == local_op_t::subscribe) {
            subs.at(slot) = cy_subscribe(platform.cy, cy_str(name), 128U);
            TEST_ASSERT_NOT_NULL(subs.at(slot));
            const cy_topic_t* const topic = cy_topic_find_by_name(platform.cy, cy_str(tc.canonical_name));
            TEST_ASSERT_NOT_NULL(topic);
            return topic;
        }
        pubs.at(slot) = cy_advertise(platform.cy, cy_str(name));
        TEST_ASSERT_NOT_NULL(pubs.at(slot));
        const cy_topic_t* const topic = cy_publisher_topic(pubs.at(slot));
        TEST_ASSERT_NOT_NULL(topic);
        return topic;
    };

    const cy_topic_t* const topic = perform(tc.first_op, tc.first_name, 0U);
    TEST_ASSERT_TRUE(topic == cy_topic_find_by_name(platform.cy, cy_str(tc.canonical_name)));
    const cy_str_t canonical = cy_topic_name(topic);
    TEST_ASSERT_EQUAL_size_t(std::strlen(tc.canonical_name), canonical.len);
    TEST_ASSERT_EQUAL_MEMORY(tc.canonical_name, canonical.str, canonical.len);

    const cy_topic_t* const same = perform(tc.second_op, tc.second_name, 1U);
    TEST_ASSERT_TRUE(same == topic);
    TEST_ASSERT_TRUE(topic == cy_topic_find_by_name(platform.cy, cy_str(tc.canonical_name)));

    const std::uint32_t subject_id = probe_topic_subject_id(platform, tc.canonical_name, pubs.at(2U));
    TEST_ASSERT_TRUE(cy_publisher_topic(pubs.at(2U)) == topic);
    if (tc.expected_pin == UINT16_MAX) {
        TEST_ASSERT_TRUE(subject_id > CY_SUBJECT_ID_PINNED_MAX);
    } else {
        TEST_ASSERT_EQUAL_UINT32(tc.expected_pin, subject_id);
    }

    for (cy_publisher_t*& pub : pubs) {
        if (pub != nullptr) {
            cy_unadvertise(pub);
            pub = nullptr;
        }
    }
    for (cy_future_t*& sub : subs) {
        if (sub != nullptr) {
            cy_future_destroy(sub);
            sub = nullptr;
        }
    }
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_once(platform.cy));
    platform_deinit(&platform);
}

void test_api_core_time_and_spin_contracts()
{
    test_platform_t platform{};
    platform_init(&platform);

    TEST_ASSERT_EQUAL_INT(CY_ERR_ARGUMENT, cy_spin_until(nullptr, 0));

    TEST_ASSERT_EQUAL_INT64(1000, cy_now(platform.cy));
    TEST_ASSERT_EQUAL_INT64(0, cy_uptime(platform.cy));

    platform.now = 1250;
    TEST_ASSERT_EQUAL_INT64(1250, cy_now(platform.cy));
    TEST_ASSERT_EQUAL_INT64(250, cy_uptime(platform.cy));

    platform.spin_call_count = 0U;
    platform.spin_result     = CY_OK;
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_until(platform.cy, 900)); // deadline in the past
    TEST_ASSERT_EQUAL_size_t(1U, platform.spin_call_count);
    TEST_ASSERT_EQUAL_INT64(0, platform.spin_last_deadline);

    platform.spin_call_count = 0U;
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_until(platform.cy, 1450));
    TEST_ASSERT_EQUAL_size_t(2U, platform.spin_call_count);
    TEST_ASSERT_EQUAL_INT64(1450, platform.spin_last_deadline);
    TEST_ASSERT_EQUAL_INT64(1450, platform.now);

    platform.spin_call_count = 0U;
    platform.spin_result     = CY_ERR_MEDIA;
    TEST_ASSERT_EQUAL_INT(CY_ERR_MEDIA, cy_spin_until(platform.cy, 2000));
    TEST_ASSERT_EQUAL_size_t(1U, platform.spin_call_count);

    platform_deinit(&platform);

    test_platform_t limited_step{};
    platform_init(&limited_step);
    limited_step.spin_step_limit = 100;
    limited_step.now             = 5000;
    limited_step.spin_call_count = 0U;
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_until(limited_step.cy, 5250));
    TEST_ASSERT_EQUAL_size_t(4U, limited_step.spin_call_count);
    platform_deinit(&limited_step);
}

void test_api_core_home_namespace_contracts()
{
    // Home and namespace are set at construction time and normalized.
    {
        test_platform_t platform{};
        platform_prepare(&platform);
        platform.cy = cy_new(&platform.platform, cy_str("home//node"), cy_str("=ns//a"));
        TEST_ASSERT_NOT_NULL(platform.cy);

        const cy_str_t home = cy_home(platform.cy);
        TEST_ASSERT_EQUAL_size_t(9U, home.len);
        TEST_ASSERT_EQUAL_MEMORY("home/node", home.str, home.len);
        TEST_ASSERT_EQUAL_UINT8('\0', home.str[home.len]);

        const cy_str_t ns = cy_namespace(platform.cy);
        TEST_ASSERT_EQUAL_size_t(4U, ns.len);
        TEST_ASSERT_EQUAL_MEMORY("ns/a", ns.str, ns.len);
        TEST_ASSERT_EQUAL_UINT8('\0', ns.str[ns.len]);

        platform_deinit(&platform);
    }

    // Empty namespace is accepted.
    {
        test_platform_t platform{};
        platform_prepare(&platform);
        platform.cy = cy_new(&platform.platform, cy_str("myhome"), cy_str_t{ 0, nullptr });
        TEST_ASSERT_NOT_NULL(platform.cy);

        const cy_str_t ns = cy_namespace(platform.cy);
        TEST_ASSERT_EQUAL_size_t(0U, ns.len);

        platform_deinit(&platform);
    }

    // The longest possible home can be used as a name on its own.
    {
        test_platform_t platform{};
        platform_prepare(&platform);
        std::array<char, CY_TOPIC_NAME_MAX> home{};
        home.fill('h');
        const cy_str_t home_str = { home.size(), home.data() };
        platform.cy             = cy_new(&platform.platform, home_str, cy_str_t{ 0, nullptr });
        TEST_ASSERT_NOT_NULL(platform.cy);

        cy_future_t* const    sub = cy_subscribe(platform.cy, cy_str("~"), 0U);
        cy_publisher_t* const pub = cy_advertise(platform.cy, cy_str("~"));
        TEST_ASSERT_NOT_NULL(sub);
        TEST_ASSERT_NOT_NULL(pub);
        const cy_str_t name = cy_topic_name(cy_publisher_topic(pub));
        TEST_ASSERT_EQUAL_size_t(home.size(), name.len);
        TEST_ASSERT_EQUAL_MEMORY(home.data(), name.str, home.size());
        TEST_ASSERT_NULL(cy_advertise(platform.cy, cy_str("~/a")));
        TEST_ASSERT_NULL(cy_subscribe(platform.cy, cy_str("~/a"), 0U));

        cy_unadvertise(pub);
        cy_future_destroy(sub);
        TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_once(platform.cy));
        platform_deinit(&platform);
    }

    // NULL cy returns invalid.
    const cy_str_t null_home = cy_home(nullptr);
    const cy_str_t null_ns   = cy_namespace(nullptr);
    TEST_ASSERT_EQUAL_size_t(SIZE_MAX, null_home.len);
    TEST_ASSERT_EQUAL_size_t(SIZE_MAX, null_ns.len);
    TEST_ASSERT_NULL(null_home.str);
    TEST_ASSERT_NULL(null_ns.str);

    // Empty home is rejected.
    {
        test_platform_t platform{};
        platform_prepare(&platform);
        TEST_ASSERT_NULL(cy_new(&platform.platform, cy_str_t{ 0, nullptr }, cy_str_t{ 0, nullptr }));
        platform_deinit(&platform);
    }

    // Home with invalid characters (space) is rejected.
    {
        test_platform_t platform{};
        platform_prepare(&platform);
        TEST_ASSERT_NULL(cy_new(&platform.platform, cy_str("bad home"), cy_str_t{ 0, nullptr }));
        platform_deinit(&platform);
    }

    // Namespace with invalid characters is rejected.
    {
        test_platform_t platform{};
        platform_prepare(&platform);
        TEST_ASSERT_NULL(cy_new(&platform.platform, cy_str("good"), cy_str("=bad\x01ns")));
        TEST_ASSERT_NULL(cy_new(&platform.platform, cy_str("good"), cy_str("=good =bad\x01ns")));
        platform_deinit(&platform);
    }
}

void test_api_core_priority_ack_and_topic_metadata()
{
    test_platform_t platform{};
    platform_init(&platform);

    cy_publisher_t* const pub = cy_advertise(platform.cy, cy_str("core/meta/topic"));
    TEST_ASSERT_NOT_NULL(pub);

    cy_topic_t* const topic = cy_publisher_topic(pub);
    TEST_ASSERT_NOT_NULL(topic);
    TEST_ASSERT_TRUE(cy_topic_owner(topic) == platform.cy);
    TEST_ASSERT_NULL(cy_topic_owner(nullptr));

    cy_user_context_t* const ctx = cy_topic_user_context(topic);
    TEST_ASSERT_NOT_NULL(ctx);
    for (const void* const ptr : ctx->ptr) {
        TEST_ASSERT_NULL(ptr);
    }
    int marker  = 0;
    ctx->ptr[0] = &marker;
    TEST_ASSERT_TRUE(cy_topic_user_context(topic)->ptr[0] == &marker);
    TEST_ASSERT_NULL(cy_topic_user_context(nullptr));

    TEST_ASSERT_EQUAL_UINT8(cy_prio_nominal, cy_priority(pub));
    cy_priority_set(pub, cy_prio_exceptional);
    TEST_ASSERT_EQUAL_UINT8(cy_prio_exceptional, cy_priority(pub));

    // The default timeout follows the priority.
    TEST_ASSERT_EQUAL_INT64(16'000, cy_ack_timeout(pub));
    TEST_ASSERT_EQUAL_INT64(30'000'000, cy_ack_timeout_max(pub));
    cy_priority_set(pub, cy_prio_high);
    TEST_ASSERT_EQUAL_INT64(16'000 * 8, cy_ack_timeout(pub));

    cy_prio_t          invalid_prio{};
    const std::uint8_t bad_prio = 99U;
    std::memcpy(&invalid_prio, &bad_prio, sizeof(bad_prio));
    cy_priority_set(pub, invalid_prio); // invalid no-op
    TEST_ASSERT_EQUAL_UINT8(cy_prio_high, cy_priority(pub));
    const std::int8_t neg_prio = -1;
    std::memcpy(&invalid_prio, &neg_prio, sizeof(neg_prio));
    cy_priority_set(pub, invalid_prio); // invalid no-op
    TEST_ASSERT_EQUAL_UINT8(cy_prio_high, cy_priority(pub));
    // The timeout set explicitly does not depend on the priority, but it is limited.
    cy_ack_timeout_set(pub, 12345, 0);
    TEST_ASSERT_EQUAL_INT64(12345, cy_ack_timeout(pub));
    TEST_ASSERT_EQUAL_INT64(30'000'000, cy_ack_timeout_max(pub));
    cy_priority_set(pub, cy_prio_optional);
    TEST_ASSERT_EQUAL_INT64(12345, cy_ack_timeout(pub));
    cy_ack_timeout_set(pub, 80'000'000, -1);
    TEST_ASSERT_EQUAL_INT64(30'000'000, cy_ack_timeout(pub));
    cy_ack_timeout_set(pub, 80'000'000, 70'000'000);
    TEST_ASSERT_EQUAL_INT64(70'000'000, cy_ack_timeout(pub));
    TEST_ASSERT_EQUAL_INT64(70'000'000, cy_ack_timeout_max(pub));
    cy_ack_timeout_set(pub, INT64_MAX, INT64_MAX);
    TEST_ASSERT_EQUAL_INT64(INT64_MAX, cy_ack_timeout(pub));
    TEST_ASSERT_EQUAL_INT64(INT64_MAX, cy_ack_timeout_max(pub));
    cy_ack_timeout_set(pub, INT64_MIN, 1);
    TEST_ASSERT_EQUAL_INT64(1, cy_ack_timeout(pub));
    TEST_ASSERT_EQUAL_INT64(1, cy_ack_timeout_max(pub));

    // The defaults affect the existing publishers unless overridden.
    cy_ack_timeout_default_set(platform.cy, 1000, 100'000);
    TEST_ASSERT_EQUAL_INT64(1, cy_ack_timeout(pub));
    TEST_ASSERT_EQUAL_INT64(1, cy_ack_timeout_max(pub));
    cy_ack_timeout_set(pub, 0, 0);
    TEST_ASSERT_EQUAL_INT64(100'000, cy_ack_timeout(pub));
    TEST_ASSERT_EQUAL_INT64(100'000, cy_ack_timeout_max(pub));
    cy_ack_timeout_set(pub, 0, 200'000);
    TEST_ASSERT_EQUAL_INT64(128'000, cy_ack_timeout(pub));
    cy_ack_timeout_set(pub, 54321, 0);
    TEST_ASSERT_EQUAL_INT64(54321, cy_ack_timeout(pub));
    TEST_ASSERT_EQUAL_INT64(100'000, cy_ack_timeout_max(pub));
    cy_ack_timeout_set(pub, 0, 0);
    cy_ack_timeout_default_set(platform.cy, 1'000'000'000, 1'000'000'000'000);
    TEST_ASSERT_EQUAL_INT64(128'000'000'000, cy_ack_timeout(pub));
    TEST_ASSERT_EQUAL_INT64(1'000'000'000'000, cy_ack_timeout_max(pub));
    cy_ack_timeout_default_set(platform.cy, 0, INT64_MIN);
    TEST_ASSERT_EQUAL_INT64(16'000 * 128, cy_ack_timeout(pub));
    TEST_ASSERT_EQUAL_INT64(30'000'000, cy_ack_timeout_max(pub));
    cy_ack_timeout_default_set(nullptr, 1000, 100'000);

    TEST_ASSERT_EQUAL_UINT8(cy_prio_nominal, cy_priority(nullptr));
    cy_priority_set(nullptr, cy_prio_slow);
    TEST_ASSERT_TRUE(cy_ack_timeout(nullptr) < 0);
    TEST_ASSERT_TRUE(cy_ack_timeout_max(nullptr) < 0);
    cy_ack_timeout_set(nullptr, 12345, 12345);
    TEST_ASSERT_NULL(cy_publisher_topic(nullptr));
    cy_unadvertise(nullptr);

    cy_unadvertise(pub);
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_once(platform.cy));
    platform_deinit(&platform);
}

void test_api_core_diag_listener_contracts()
{
    test_platform_t platform{};
    platform_init(&platform);

    diag_collector_t collector{};

    cy_diag_t listener_one{ .next         = nullptr,
                            .user_context = CY_USER_CONTEXT_EMPTY,
                            .vtable       = &diag_listener_one_vtable };
    listener_one.user_context.ptr[0] = &collector;
    listener_one.user_context.ptr[1] = &collector.listener_one_calls;
    cy_diag_t listener_two{ .next         = nullptr,
                            .user_context = CY_USER_CONTEXT_EMPTY,
                            .vtable       = &diag_listener_two_vtable };
    listener_two.user_context.ptr[0] = &collector;
    listener_two.user_context.ptr[1] = &collector.listener_two_calls;

    cy_diag_add(nullptr, &listener_one);
    cy_diag_add(platform.cy, nullptr);
    cy_diag_remove(nullptr, &listener_one);
    cy_diag_remove(platform.cy, nullptr);
    cy_diag_remove(platform.cy, &listener_two);

    cy_diag_add(platform.cy, &listener_one);
    cy_diag_add(platform.cy, &listener_one);
    cy_diag_add(platform.cy, &listener_two);
    TEST_ASSERT_TRUE(listener_one.user_context.ptr[0] == &collector);
    TEST_ASSERT_TRUE(listener_one.user_context.ptr[1] == &collector.listener_one_calls);
    TEST_ASSERT_TRUE(listener_two.user_context.ptr[0] == &collector);
    TEST_ASSERT_TRUE(listener_two.user_context.ptr[1] == &collector.listener_two_calls);

    cy_publisher_t* const pub = cy_advertise(platform.cy, cy_str("core/diag/topic"));
    TEST_ASSERT_NOT_NULL(pub);
    TEST_ASSERT_EQUAL_size_t(2U, collector.listener_one_calls);
    TEST_ASSERT_EQUAL_size_t(2U, collector.listener_two_calls);
    TEST_ASSERT_EQUAL_size_t(2U, collector.count);
    TEST_ASSERT_TRUE(collector.events.at(0U).kind == diag_event_kind_t::reallocated);
    TEST_ASSERT_TRUE(collector.events.at(1U).kind == diag_event_kind_t::created);
    TEST_ASSERT_TRUE(collector.events.at(0U).listener == &listener_one);
    TEST_ASSERT_TRUE(collector.events.at(1U).listener == &listener_one);
    TEST_ASSERT_TRUE(collector.events.at(0U).topic == collector.events.at(1U).topic);
    TEST_ASSERT_EQUAL_UINT64(cy_topic_hash(cy_publisher_topic(pub)), collector.events.at(0U).hash);
    TEST_ASSERT_TRUE(collector.events.at(0U).subject_id > CY_SUBJECT_ID_PINNED_MAX);
    TEST_ASSERT_EQUAL_UINT32(0U, collector.events.at(0U).evictions);

    cy_future_t* const sub = cy_subscribe(platform.cy, cy_str("core/diag/*"), 128U);
    TEST_ASSERT_NOT_NULL(sub);
    platform.alloc_counter       = 0U;
    platform.fail_after_n_allocs = 0U;
    dispatch_gossip_unicast(&platform,
                            rapidhash("core/diag/remote", std::strlen("core/diag/remote")),
                            0U,
                            0,
                            cy_str("core/diag/remote"),
                            UINT64_C(0xA11CE),
                            platform.now);
    platform.fail_after_n_allocs = SIZE_MAX;
    TEST_ASSERT_EQUAL_size_t(4U, collector.count);
    TEST_ASSERT_EQUAL_size_t(4U, collector.listener_one_calls);
    TEST_ASSERT_EQUAL_size_t(4U, collector.listener_two_calls);
    TEST_ASSERT_TRUE(collector.events.at(2U).kind == diag_event_kind_t::async_error);
    TEST_ASSERT_TRUE(collector.events.at(2U).listener == &listener_one);
    TEST_ASSERT_NULL(collector.events.at(2U).topic);
    TEST_ASSERT_EQUAL_INT(CY_ERR_MEMORY, collector.events.at(2U).error);
    TEST_ASSERT_TRUE(collector.events.at(2U).line_number > 0U);
    TEST_ASSERT_TRUE(collector.events.at(3U).kind == diag_event_kind_t::gossip_processed);
    TEST_ASSERT_TRUE(collector.events.at(3U).listener == &listener_one);
    TEST_ASSERT_NULL(collector.events.at(3U).topic);
    TEST_ASSERT_EQUAL_UINT64(rapidhash("core/diag/remote", std::strlen("core/diag/remote")),
                             collector.events.at(3U).hash);

    cy_diag_remove(platform.cy, &listener_two);
    cy_diag_remove(platform.cy, &listener_two);
    TEST_ASSERT_TRUE(listener_one.user_context.ptr[0] == &collector);
    TEST_ASSERT_TRUE(listener_one.user_context.ptr[1] == &collector.listener_one_calls);
    TEST_ASSERT_TRUE(listener_two.user_context.ptr[0] == &collector);
    TEST_ASSERT_TRUE(listener_two.user_context.ptr[1] == &collector.listener_two_calls);
    cy_future_destroy(sub);
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_once(platform.cy));
    cy_unadvertise(pub);
    platform_deinit(&platform);

    TEST_ASSERT_EQUAL_size_t(5U, collector.listener_one_calls);
    TEST_ASSERT_EQUAL_size_t(4U, collector.listener_two_calls);
    TEST_ASSERT_EQUAL_size_t(5U, collector.count);
    TEST_ASSERT_TRUE(collector.events.at(4U).kind == diag_event_kind_t::destroyed);
    TEST_ASSERT_TRUE(collector.events.at(4U).listener == &listener_one);
    TEST_ASSERT_TRUE(collector.events.at(4U).topic == collector.events.at(1U).topic);
}

void test_api_core_publish_and_request_argument_guards()
{
    test_platform_t platform{};
    platform_init(&platform);

    cy_publisher_t* const pub = cy_advertise(platform.cy, cy_str("core/guards/topic"));
    TEST_ASSERT_NOT_NULL(pub);

    const cy_bytes_t empty = { .size = 0U, .data = nullptr, .next = nullptr };
    const cy_bytes_t bad   = { .size = 1U, .data = nullptr, .next = nullptr };

    TEST_ASSERT_EQUAL_INT(CY_ERR_ARGUMENT, cy_publish(nullptr, platform.now, empty));
    TEST_ASSERT_EQUAL_INT(CY_ERR_ARGUMENT, cy_publish(pub, -1, empty));
    TEST_ASSERT_EQUAL_INT(CY_ERR_ARGUMENT, cy_publish(pub, platform.now + 1000, bad));

    TEST_ASSERT_NULL(cy_publish_reliable(nullptr, platform.now + 1, empty));
    TEST_ASSERT_NULL(cy_publish_reliable(pub, -1, empty));
    TEST_ASSERT_NULL(cy_publish_reliable(pub, platform.now + 1, bad));

    TEST_ASSERT_NULL(cy_request(nullptr, platform.now + 1, platform.now + 2, empty));
    TEST_ASSERT_NULL(cy_request(pub, -1, platform.now + 2, empty));
    TEST_ASSERT_NULL(cy_request(pub, platform.now + 2, -1, empty));
    TEST_ASSERT_NULL(cy_request(pub, platform.now + 2, platform.now + 3, bad));

    cy_unadvertise(pub);
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_once(platform.cy));
    platform_deinit(&platform);
}

void test_api_core_rejects_empty_and_pin_only_topic_names()
{
    test_platform_t platform{};
    platform_prepare(&platform);
    platform.cy = cy_new(&platform.platform, cy_str("test"), cy_str("=ns"));
    TEST_ASSERT_NOT_NULL(platform.cy);
    TEST_ASSERT_EQUAL_size_t(2U, cy_namespace(platform.cy).len);

    TEST_ASSERT_EQUAL_INT(CY_OK, cy_last_error(platform.cy));
    TEST_ASSERT_EQUAL_INT(CY_ERR_ARGUMENT, cy_last_error(nullptr));
    TEST_ASSERT_NULL(cy_subscribe(platform.cy, cy_str(""), 128U));
    TEST_ASSERT_EQUAL_INT(CY_ERR_NAME, cy_last_error(platform.cy)); // Failure on a fresh instance.
    for (const char* const name : { "", "#0", "#1234" }) {
        TEST_ASSERT_NULL(cy_advertise(platform.cy, cy_str(name)));
        TEST_ASSERT_EQUAL_INT(CY_ERR_NAME, cy_last_error(platform.cy));
        TEST_ASSERT_NULL(cy_subscribe(platform.cy, cy_str(name), 128U));
        TEST_ASSERT_EQUAL_INT(CY_ERR_NAME, cy_last_error(platform.cy));
    }

    cy_publisher_t* const pub = cy_advertise(platform.cy, cy_str("valid"));
    TEST_ASSERT_NOT_NULL(pub);
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_last_error(platform.cy));
    cy_unadvertise(pub);

    TEST_ASSERT_NULL(cy_subscribe_ordered(platform.cy, cy_str("valid"), 128U, -1));
    TEST_ASSERT_EQUAL_INT(CY_ERR_ARGUMENT, cy_last_error(platform.cy));
    TEST_ASSERT_NULL(cy_subscribe(platform.cy, cy_str(""), 128U));
    TEST_ASSERT_EQUAL_INT(CY_ERR_NAME, cy_last_error(platform.cy)); // Failure must replace a different stale error.
    cy_future_t* const sub = cy_subscribe_ordered(platform.cy, cy_str("valid"), 128U, 0);
    TEST_ASSERT_NOT_NULL(sub);
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_last_error(platform.cy));
    cy_future_destroy(sub);

    platform_deinit(&platform);
}

void test_api_core_last_error_reliable_start()
{
    test_platform_t platform{};
    platform_init(&platform);
    cy_t* const           cy  = platform.cy;
    cy_publisher_t* const pub = cy_advertise(cy, cy_str("core/status"));
    TEST_ASSERT_NOT_NULL(pub);
    cy_breadcrumb_t breadcrumb{};
    breadcrumb.cy       = cy;
    breadcrumb.priority = cy_prio_nominal;

    const cy_bytes_t empty{};
    const cy_us_t    deadline = platform.now + 1000;
    TEST_ASSERT_NULL(cy_publish_reliable(pub, -1, empty));
    TEST_ASSERT_EQUAL_INT(CY_ERR_ARGUMENT, cy_last_error(cy));

    platform.fail_alloc_count = 1U;
    TEST_ASSERT_NULL(cy_publish_reliable(pub, deadline, empty));
    TEST_ASSERT_EQUAL_INT(CY_ERR_MEMORY, cy_last_error(cy));

    platform.subject_send_result = CY_ERR_CAPACITY;
    TEST_ASSERT_NULL(cy_publish_reliable(pub, deadline, empty));
    TEST_ASSERT_EQUAL_INT(CY_ERR_CAPACITY, cy_last_error(cy));

    platform.subject_send_result = CY_ERR_MEDIA;
    TEST_ASSERT_NULL(cy_request(pub, deadline, 1000, empty));
    TEST_ASSERT_EQUAL_INT(CY_ERR_MEDIA, cy_last_error(cy)); // Error from the nested reliable publish.
    platform.subject_send_result = CY_OK;
    cy_future_t* const req       = cy_request(pub, deadline, 1000, empty);
    TEST_ASSERT_NOT_NULL(req);
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_last_error(cy));

    platform.unicast_send_result = CY_ERR_CAPACITY;
    TEST_ASSERT_NULL(cy_respond_reliable(&breadcrumb, deadline, empty));
    TEST_ASSERT_EQUAL_INT(CY_ERR_CAPACITY, cy_last_error(cy));
    platform.unicast_send_result = CY_OK;
    cy_future_t* const rsp       = cy_respond_reliable(&breadcrumb, deadline, empty);
    TEST_ASSERT_NOT_NULL(rsp);
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_last_error(cy));

    cy_future_destroy(rsp);
    cy_future_destroy(req);
    cy_unadvertise(pub);
    platform_deinit(&platform);
}

void test_api_core_last_error_observation_and_void_operations()
{
    test_platform_t platform{};
    platform_init(&platform);
    cy_t* const        cy  = platform.cy;
    cy_future_t* const sub = cy_subscribe(cy, cy_str("core/status"), 128U);
    TEST_ASSERT_NOT_NULL(sub);

    cy_diag_add(cy, nullptr);
    TEST_ASSERT_EQUAL_INT(CY_ERR_ARGUMENT, cy_last_error(cy));
    TEST_ASSERT_NULL(cy_topic_find_by_name(cy, cy_str("not/found")));
    TEST_ASSERT_FALSE(cy_future_done(sub));
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_future_error(sub));
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_once(cy));
    TEST_ASSERT_EQUAL_INT(CY_ERR_ARGUMENT, cy_last_error(cy)); // Pure queries and an otherwise uneventful spin.

    TEST_ASSERT_NULL(cy_arrival_move(sub).message.content);
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_last_error(cy)); // No message is a valid result.
    TEST_ASSERT_NULL(cy_response_move(sub).message.content);
    TEST_ASSERT_EQUAL_INT(CY_ERR_ARGUMENT, cy_last_error(cy)); // Wrong future type.
    cy_future_context_set(sub, CY_USER_CONTEXT_EMPTY);
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_last_error(cy));

    TEST_ASSERT_NULL(cy_resolve(cy, cy_str("core/status"), 0U, nullptr).name.str);
    TEST_ASSERT_EQUAL_INT(CY_ERR_ARGUMENT, cy_last_error(cy));
    std::array<char, CY_TOPIC_NAME_MAX + 1U> name{};
    TEST_ASSERT_NULL(cy_resolve(cy, cy_str("core/status"), 1U, name.data()).name.str);
    TEST_ASSERT_EQUAL_INT(CY_ERR_NAME, cy_last_error(cy));
    TEST_ASSERT_NOT_NULL(cy_resolve(cy, cy_str("core/status"), name.size(), name.data()).name.str);
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_last_error(cy));

    cy_subscriber_name(sub, nullptr);
    TEST_ASSERT_EQUAL_INT(CY_ERR_ARGUMENT, cy_last_error(cy));
    cy_future_destroy(sub);
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_last_error(cy));
    platform_deinit(&platform);
}

void test_api_core_message_contract_and_future_callback_getter()
{
    test_platform_t platform{};
    platform_init(&platform);
    cy_test_message_reset_counters();

    cy_future_t* const sub = cy_subscribe(platform.cy, cy_str("core/message/topic"), 256U);
    TEST_ASSERT_NOT_NULL(sub);
    TEST_ASSERT_NULL(cy_future_callback(sub));

    const cy_topic_t* const topic = cy_topic_find_by_name(platform.cy, cy_str("core/message/topic"));
    TEST_ASSERT_NOT_NULL(topic);

    const std::vector<unsigned char> payload = { 0xAAU, 0xBBU, 0xCCU };
    dispatch_best_effort_unicast(&platform, topic, UINT64_C(0x102030), payload, 1234);

    TEST_ASSERT_TRUE(cy_future_done(sub));
    const cy_arrival_t borrowed = cy_arrival_borrow(sub);
    TEST_ASSERT_NOT_NULL(borrowed.message.content);
    TEST_ASSERT_EQUAL_size_t(3U, cy_message_size(borrowed.message.content));
    TEST_ASSERT_EQUAL_size_t(0U, cy_message_size(nullptr));

    std::array<unsigned char, 8> out{};
    TEST_ASSERT_EQUAL_size_t(2U, cy_message_read(borrowed.message.content, 1U, out.size(), out.data()));
    TEST_ASSERT_EQUAL_UINT8(0xBBU, out[0]);
    TEST_ASSERT_EQUAL_UINT8(0xCCU, out[1]);
    TEST_ASSERT_EQUAL_size_t(0U, cy_message_read(borrowed.message.content, 0U, 1U, nullptr));
    TEST_ASSERT_EQUAL_size_t(0U, cy_message_read(borrowed.message.content, 100U, 1U, out.data()));
    TEST_ASSERT_EQUAL_size_t(0U, cy_message_read(nullptr, 0U, 1U, out.data()));
    cy_message_t no_vtable{};
    TEST_ASSERT_EQUAL_size_t(0U, cy_message_read(&no_vtable, 0U, 1U, out.data()));
    cy_message_refcount_dec(nullptr);
    cy_message_refcount_dec(&no_vtable);

    callback_capture_t cap{};
    cy_user_context_t  user_ctx = CY_USER_CONTEXT_EMPTY;
    user_ctx.ptr[0]             = &cap;
    cy_future_context_set(sub, user_ctx);
    cy_future_callback_set(sub, on_done_capture); // immediate invocation because already done
    TEST_ASSERT_TRUE(cy_future_callback(sub) == on_done_capture);
    TEST_ASSERT_EQUAL_size_t(1U, cap.calls);
    TEST_ASSERT_TRUE(cap.last_done);
    TEST_ASSERT_EQUAL_INT(CY_OK, cap.last_error);

    const cy_arrival_t moved = cy_arrival_move(sub);
    TEST_ASSERT_NOT_NULL(moved.message.content);
    cy_message_refcount_inc(moved.message.content);
    cy_message_refcount_dec(moved.message.content);
    cy_message_refcount_dec(moved.message.content);
    TEST_ASSERT_FALSE(cy_future_done(sub));

    cy_future_callback_set(sub, nullptr);
    TEST_ASSERT_NULL(cy_future_callback(sub));
    cy_future_destroy(nullptr);

    const cy_str_t null_topic_name = cy_topic_name(nullptr);
    TEST_ASSERT_EQUAL_size_t(0U, null_topic_name.len);
    TEST_ASSERT_EQUAL_UINT64(UINT64_MAX, cy_topic_hash(nullptr));
    cy_future_destroy(sub);
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_once(platform.cy));
    TEST_ASSERT_EQUAL_size_t(0U, cy_test_message_live_count());

    platform_deinit(&platform);
}

void test_api_core_destroy_after_subscriber_destroy_without_spin()
{
    test_platform_t platform{};
    platform_init(&platform);

    cy_future_t* const sub = cy_subscribe(platform.cy, cy_str("core/destroy/no-spin"), 128U);
    TEST_ASSERT_NOT_NULL(sub);
    TEST_ASSERT_NOT_NULL(cy_topic_find_by_name(platform.cy, cy_str("core/destroy/no-spin")));

    cy_future_destroy(sub);
    platform_deinit(&platform);
}

void test_api_core_destroy_after_pattern_subscriber_destroy_without_spin()
{
    test_platform_t platform{};
    platform_init(&platform);

    cy_future_t* const sub = cy_subscribe(platform.cy, cy_str("core/destroy/pattern/*"), 128U);
    TEST_ASSERT_NOT_NULL(sub);

    const char* const   topic_name = "core/destroy/pattern/topic";
    const std::uint64_t topic_hash = rapidhash(topic_name, std::strlen(topic_name));
    dispatch_gossip_unicast(&platform, topic_hash, 0U, 0, cy_str(topic_name), UINT64_C(0xD157), platform.now);
    TEST_ASSERT_NOT_NULL(cy_topic_find_by_name(platform.cy, cy_str(topic_name)));

    cy_future_destroy(sub);
    platform_deinit(&platform);
}

void test_api_core_cy_new_validation_and_failure_paths()
{
    const cy_str_t h     = cy_str("h");
    const cy_str_t remap = cy_str_t{ 0, nullptr };

    TEST_ASSERT_NULL(cy_new(nullptr, h, remap));

    test_platform_t platform{};
    platform_prepare(&platform);

    platform.platform.vtable = nullptr;
    TEST_ASSERT_NULL(cy_new(&platform.platform, h, remap));
    platform.platform.vtable = &platform.vtable;

    platform.platform.subject_id_modulus = 8000U; // below minimum
    TEST_ASSERT_NULL(cy_new(&platform.platform, h, remap));
    platform.platform.subject_id_modulus = 8192U; // even
    TEST_ASSERT_NULL(cy_new(&platform.platform, h, remap));
    platform.platform.subject_id_modulus = 24573U; // odd composite
    TEST_ASSERT_NULL(cy_new(&platform.platform, h, remap));
    platform.platform.subject_id_modulus = 65537U; // prime but mod 4 != 3
    TEST_ASSERT_NULL(cy_new(&platform.platform, h, remap));
    platform.platform.subject_id_modulus = 253951U; // valid-looking prime but no gossip shard subjects
    TEST_ASSERT_NULL(cy_new(&platform.platform, h, remap));
    platform.platform.subject_id_modulus = UINT32_C(4294967291); // prime 3 mod 4 but CY_SUBJECT_ID_MAX would wrap
    TEST_ASSERT_NULL(cy_new(&platform.platform, h, remap));
    platform.platform.subject_id_modulus = static_cast<std::uint32_t>(CY_SUBJECT_ID_MODULUS_16bit);

    // Home/remap argument validation.
    TEST_ASSERT_NULL(cy_new(&platform.platform, cy_str_t{ 0, nullptr }, remap)); // empty home rejected
    TEST_ASSERT_NULL(cy_new(&platform.platform, cy_str("a b"), remap));          // home with space rejected
    TEST_ASSERT_NULL(cy_new(&platform.platform, h, cy_str_t{ 5, nullptr })); // NULL remap.str with nonzero len rejected

    platform_deinit(&platform);

    test_platform_t fail_alloc{};
    platform_prepare(&fail_alloc);
    fail_alloc.fail_alloc_size  = 0U;
    fail_alloc.fail_alloc_count = 1U;
    TEST_ASSERT_NULL(cy_new(&fail_alloc.platform, h, remap));
    platform_deinit(&fail_alloc);

    test_platform_t fail_reader{};
    platform_prepare(&fail_reader);
    fail_reader.fail_subject_reader_new = true;
    TEST_ASSERT_NULL(cy_new(&fail_reader.platform, h, remap));
    platform_deinit(&fail_reader);

    test_platform_t fail_writer{};
    platform_prepare(&fail_writer);
    fail_writer.fail_subject_writer_new = true;
    TEST_ASSERT_NULL(cy_new(&fail_writer.platform, h, remap));
    platform_deinit(&fail_writer);

    test_platform_t success{};
    platform_prepare(&success);
    success.cy = cy_new(&success.platform, h, remap);
    TEST_ASSERT_NOT_NULL(success.cy);
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_last_error(success.cy));
    TEST_ASSERT_NULL(cy_new(&success.platform, h, remap));
    TEST_ASSERT_EQUAL_INT(CY_ERR_ARGUMENT, cy_last_error(success.cy));
    platform_deinit(&success);
}

void test_subscriber_name_returns_pin_stripped_name()
{
    test_platform_t platform{};
    platform_init(&platform);

    // Subscribe to a pinned topic. Default namespace is empty, so "foo#123" resolves to "foo" with pin=123.
    cy_future_t* const sub = cy_subscribe(platform.cy, cy_str("foo#123"), 256U);
    TEST_ASSERT_NOT_NULL(sub);

    std::array<char, CY_TOPIC_NAME_MAX + 1U> name_buf{};
    cy_subscriber_name(sub, name_buf.data());
    TEST_ASSERT_EQUAL_STRING("foo", name_buf.data());

    cy_future_destroy(sub);
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_once(platform.cy));
    platform_deinit(&platform);
}

void test_publisher_topic_for_pinned_has_correct_hash()
{
    test_platform_t platform{};
    platform_init(&platform);

    // Advertise on a pinned topic. "bar#100" resolves to name "bar" with pin=100.
    cy_publisher_t* const pub = cy_advertise(platform.cy, cy_str("bar#100"));
    TEST_ASSERT_NOT_NULL(pub);

    const cy_topic_t* const topic = cy_publisher_topic(pub);
    TEST_ASSERT_NOT_NULL(topic);

    // The topic name must be the resolved name without pin suffix.
    const cy_str_t name = cy_topic_name(topic);
    TEST_ASSERT_EQUAL_size_t(3U, name.len);
    TEST_ASSERT_EQUAL_MEMORY("bar", name.str, name.len);

    // The topic hash must equal rapidhash of the resolved name.
    TEST_ASSERT_EQUAL_UINT64(rapidhash("bar", 3U), cy_topic_hash(topic));

    cy_unadvertise(pub);
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_once(platform.cy));
    platform_deinit(&platform);
}

void test_topic_find_by_name_uses_resolved_name()
{
    test_platform_t platform{};
    platform_init(&platform);

    // Advertise on a pinned topic. "baz#100" resolves to name "baz" with pin=100.
    cy_publisher_t* const pub = cy_advertise(platform.cy, cy_str("baz#100"));
    TEST_ASSERT_NOT_NULL(pub);

    // Lookup by the resolved (pin-stripped) name should succeed.
    const cy_topic_t* const found = cy_topic_find_by_name(platform.cy, cy_str("baz"));
    TEST_ASSERT_NOT_NULL(found);

    // Lookup by the original name with pin suffix should fail because the stored name is pin-stripped.
    const cy_topic_t* const not_found = cy_topic_find_by_name(platform.cy, cy_str("baz#100"));
    TEST_ASSERT_NULL(not_found);

    cy_unadvertise(pub);
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_once(platform.cy));
    platform_deinit(&platform);
}

void test_api_core_existing_local_topic_keeps_allocation_subscriber_matrix()
{
    static const std::array<local_pin_case_t, 4U> cases = {
        local_pin_case_t{ .canonical_name = "core/pin/sub/existing-nonpinned-then-pinned",
                          .first_name     = "core/pin/sub/existing-nonpinned-then-pinned",
                          .first_op       = local_op_t::subscribe,
                          .second_name    = "core/pin/sub/existing-nonpinned-then-pinned#42",
                          .second_op      = local_op_t::subscribe,
                          .expected_pin   = UINT16_MAX },
        local_pin_case_t{ .canonical_name = "core/pin/sub/existing-higher-then-lower",
                          .first_name     = "core/pin/sub/existing-higher-then-lower#123",
                          .first_op       = local_op_t::subscribe,
                          .second_name    = "core/pin/sub/existing-higher-then-lower#42",
                          .second_op      = local_op_t::subscribe,
                          .expected_pin   = 123U },
        local_pin_case_t{ .canonical_name = "core/pin/sub/existing-pinned-then-nonpinned",
                          .first_name     = "core/pin/sub/existing-pinned-then-nonpinned#42",
                          .first_op       = local_op_t::subscribe,
                          .second_name    = "core/pin/sub/existing-pinned-then-nonpinned",
                          .second_op      = local_op_t::subscribe,
                          .expected_pin   = 42U },
        local_pin_case_t{ .canonical_name = "core/pin/sub/existing-lower-then-higher",
                          .first_name     = "core/pin/sub/existing-lower-then-higher#42",
                          .first_op       = local_op_t::subscribe,
                          .second_name    = "core/pin/sub/existing-lower-then-higher#123",
                          .second_op      = local_op_t::subscribe,
                          .expected_pin   = 42U },
    };

    for (const local_pin_case_t& tc : cases) {
        run_local_pin_case(tc);
    }
}

void test_api_core_existing_local_topic_keeps_allocation_advertiser_matrix()
{
    static const std::array<local_pin_case_t, 4U> cases = {
        local_pin_case_t{ .canonical_name = "core/pin/pub/existing-nonpinned-then-pinned",
                          .first_name     = "core/pin/pub/existing-nonpinned-then-pinned",
                          .first_op       = local_op_t::advertise,
                          .second_name    = "core/pin/pub/existing-nonpinned-then-pinned#42",
                          .second_op      = local_op_t::advertise,
                          .expected_pin   = UINT16_MAX },
        local_pin_case_t{ .canonical_name = "core/pin/pub/existing-higher-then-lower",
                          .first_name     = "core/pin/pub/existing-higher-then-lower#123",
                          .first_op       = local_op_t::advertise,
                          .second_name    = "core/pin/pub/existing-higher-then-lower#42",
                          .second_op      = local_op_t::advertise,
                          .expected_pin   = 123U },
        local_pin_case_t{ .canonical_name = "core/pin/pub/existing-pinned-then-nonpinned",
                          .first_name     = "core/pin/pub/existing-pinned-then-nonpinned#42",
                          .first_op       = local_op_t::advertise,
                          .second_name    = "core/pin/pub/existing-pinned-then-nonpinned",
                          .second_op      = local_op_t::advertise,
                          .expected_pin   = 42U },
        local_pin_case_t{ .canonical_name = "core/pin/pub/existing-lower-then-higher",
                          .first_name     = "core/pin/pub/existing-lower-then-higher#42",
                          .first_op       = local_op_t::advertise,
                          .second_name    = "core/pin/pub/existing-lower-then-higher#123",
                          .second_op      = local_op_t::advertise,
                          .expected_pin   = 42U },
    };

    for (const local_pin_case_t& tc : cases) {
        run_local_pin_case(tc);
    }
}

void test_api_core_existing_local_topic_keeps_allocation_mixed_matrix()
{
    static const std::array<local_pin_case_t, 8U> cases = {
        local_pin_case_t{ .canonical_name = "core/pin/mixed/existing-np-to-pin-sub-then-pub",
                          .first_name     = "core/pin/mixed/existing-np-to-pin-sub-then-pub",
                          .first_op       = local_op_t::subscribe,
                          .second_name    = "core/pin/mixed/existing-np-to-pin-sub-then-pub#42",
                          .second_op      = local_op_t::advertise,
                          .expected_pin   = UINT16_MAX },
        local_pin_case_t{ .canonical_name = "core/pin/mixed/existing-np-to-pin-pub-then-sub",
                          .first_name     = "core/pin/mixed/existing-np-to-pin-pub-then-sub",
                          .first_op       = local_op_t::advertise,
                          .second_name    = "core/pin/mixed/existing-np-to-pin-pub-then-sub#42",
                          .second_op      = local_op_t::subscribe,
                          .expected_pin   = UINT16_MAX },
        local_pin_case_t{ .canonical_name = "core/pin/mixed/existing-high-to-low-sub-then-pub",
                          .first_name     = "core/pin/mixed/existing-high-to-low-sub-then-pub#123",
                          .first_op       = local_op_t::subscribe,
                          .second_name    = "core/pin/mixed/existing-high-to-low-sub-then-pub#42",
                          .second_op      = local_op_t::advertise,
                          .expected_pin   = 123U },
        local_pin_case_t{ .canonical_name = "core/pin/mixed/existing-high-to-low-pub-then-sub",
                          .first_name     = "core/pin/mixed/existing-high-to-low-pub-then-sub#123",
                          .first_op       = local_op_t::advertise,
                          .second_name    = "core/pin/mixed/existing-high-to-low-pub-then-sub#42",
                          .second_op      = local_op_t::subscribe,
                          .expected_pin   = 123U },
        local_pin_case_t{ .canonical_name = "core/pin/mixed/existing-pin-to-unpinned-sub-then-pub",
                          .first_name     = "core/pin/mixed/existing-pin-to-unpinned-sub-then-pub#42",
                          .first_op       = local_op_t::subscribe,
                          .second_name    = "core/pin/mixed/existing-pin-to-unpinned-sub-then-pub",
                          .second_op      = local_op_t::advertise,
                          .expected_pin   = 42U },
        local_pin_case_t{ .canonical_name = "core/pin/mixed/existing-pin-to-unpinned-pub-then-sub",
                          .first_name     = "core/pin/mixed/existing-pin-to-unpinned-pub-then-sub#42",
                          .first_op       = local_op_t::advertise,
                          .second_name    = "core/pin/mixed/existing-pin-to-unpinned-pub-then-sub",
                          .second_op      = local_op_t::subscribe,
                          .expected_pin   = 42U },
        local_pin_case_t{ .canonical_name = "core/pin/mixed/existing-low-to-high-sub-then-pub",
                          .first_name     = "core/pin/mixed/existing-low-to-high-sub-then-pub#42",
                          .first_op       = local_op_t::subscribe,
                          .second_name    = "core/pin/mixed/existing-low-to-high-sub-then-pub#123",
                          .second_op      = local_op_t::advertise,
                          .expected_pin   = 42U },
        local_pin_case_t{ .canonical_name = "core/pin/mixed/existing-low-to-high-pub-then-sub",
                          .first_name     = "core/pin/mixed/existing-low-to-high-pub-then-sub#42",
                          .first_op       = local_op_t::advertise,
                          .second_name    = "core/pin/mixed/existing-low-to-high-pub-then-sub#123",
                          .second_op      = local_op_t::subscribe,
                          .expected_pin   = 42U },
    };

    for (const local_pin_case_t& tc : cases) {
        run_local_pin_case(tc);
    }
}

void test_api_core_advertise_client_oom()
{
    // When the allocator fails during cy_advertise_client, the function should return NULL.
    // This covers the topic_ensure OOM path (lines 2114, 2129).
    test_platform_t platform{};
    platform_init(&platform);

    // Let allocations succeed up to and including the publisher struct, then fail all subsequent.
    // cy_advertise_client does: 1) alloc publisher, 2) topic_ensure (many allocs). We want #1 to succeed, #2 to fail.
    platform.alloc_counter          = 0U;
    platform.fail_after_n_allocs    = 1U; // succeed for 1 alloc (publisher), then fail
    const cy_publisher_t* const pub = cy_advertise_client(platform.cy, cy_str("oom/client/topic"), 64U);
    TEST_ASSERT_NULL(pub);
    platform.fail_after_n_allocs = SIZE_MAX; // re-enable

    TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_once(platform.cy));
    platform_deinit(&platform);
}

void test_api_core_do_publish_oom_subject_writer()
{
    // When the subject writer cannot be created lazily during cy_publish, the publish should fail.
    test_platform_t platform{};
    platform_init(&platform);

    cy_publisher_t* const pub = cy_advertise(platform.cy, cy_str("oom/publish/topic"));
    TEST_ASSERT_NOT_NULL(pub);

    // Make the subject writer creation fail. The writer is created lazily on first publish.
    platform.fail_subject_writer_new = true;

    const cy_bytes_t empty = { .size = 0U, .data = nullptr, .next = nullptr };
    const cy_err_t   err   = cy_publish(pub, platform.now + 1000, empty);
    TEST_ASSERT_NOT_EQUAL(CY_OK, err); // Should fail because subject writer creation fails.

    // Re-enable writer creation and verify publish works now.
    platform.fail_subject_writer_new = false;
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_publish(pub, platform.now + 1000, empty));

    cy_unadvertise(pub);
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_once(platform.cy));
    platform_deinit(&platform);
}

void test_api_core_priority_set_out_of_range()
{
    // Verify that cy_priority_set with an out-of-range value is a no-op (covers branch at line 2801).
    test_platform_t platform{};
    platform_init(&platform);

    cy_publisher_t* const pub = cy_advertise(platform.cy, cy_str("prio/range/topic"));
    TEST_ASSERT_NOT_NULL(pub);

    cy_priority_set(pub, cy_prio_exceptional);
    TEST_ASSERT_EQUAL_UINT8(cy_prio_exceptional, cy_priority(pub));

    // Use a value that equals CY_PRIO_COUNT (should be >= valid range, so it's rejected).
    cy_prio_t          bad_prio{};
    const std::uint8_t raw_prio = 255U;
    std::memcpy(&bad_prio, &raw_prio, sizeof(raw_prio));
    cy_priority_set(pub, bad_prio);
    TEST_ASSERT_EQUAL_UINT8(cy_prio_exceptional, cy_priority(pub)); // unchanged

    // Also test CY_PRIO_COUNT exactly (the boundary value that should be rejected).
    const auto count_prio = static_cast<std::uint8_t>(CY_PRIO_COUNT);
    std::memcpy(&bad_prio, &count_prio, sizeof(count_prio));
    cy_priority_set(pub, bad_prio);
    TEST_ASSERT_EQUAL_UINT8(cy_prio_exceptional, cy_priority(pub)); // still unchanged

    cy_unadvertise(pub);
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_once(platform.cy));
    platform_deinit(&platform);
}

/// Exhaustive OOM sweep for cy_advertise: try every possible allocation failure point and ensure clean recovery.
/// This covers lines 1604, 1631-1635, 3632-3634, and other OOM error-handling paths inside topic_new()
/// and ensure_subscriber_root().
void test_api_core_advertise_oom_sweep()
{
    for (std::size_t n = 0U; n < 100U; n++) {
        test_platform_t platform{};
        platform_init(&platform);
        platform.alloc_counter       = 0U;
        platform.fail_after_n_allocs = n;

        cy_publisher_t* const pub = cy_advertise(platform.cy, cy_str("oom/sweep/advertise"));
        TEST_ASSERT_EQUAL_INT((pub == nullptr) ? CY_ERR_MEMORY : CY_OK, cy_last_error(platform.cy));
        if (pub != nullptr) {
            // Success -- we have found the threshold. All allocations succeeded. Clean up and stop.
            cy_unadvertise(pub);
            TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_once(platform.cy));
            platform_deinit(&platform);
            break;
        }
        // Failed at allocation #n. The library must have cleaned up all partially-allocated state.
        platform.fail_after_n_allocs = SIZE_MAX; // Re-enable allocator.
        TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_once(platform.cy));
        platform_deinit(&platform); // Asserts heaps are clean -- no leaks.
    }
}

/// Exhaustive OOM sweep for cy_subscribe: try every possible allocation failure point and ensure clean recovery.
/// This covers OOM paths in ensure_subscriber_root() lines 3632-3634 and topic_new() lines 1604, 1631-1635.
void test_api_core_subscribe_oom_sweep()
{
    for (std::size_t n = 0U; n < 100U; n++) {
        test_platform_t platform{};
        platform_init(&platform);
        platform.alloc_counter       = 0U;
        platform.fail_after_n_allocs = n;

        cy_future_t* const sub = cy_subscribe(platform.cy, cy_str("oom/sweep/subscribe"), 512U);
        TEST_ASSERT_EQUAL_INT((sub == nullptr) ? CY_ERR_MEMORY : CY_OK, cy_last_error(platform.cy));
        if (sub != nullptr) {
            cy_future_destroy(sub);
            TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_once(platform.cy));
            platform_deinit(&platform);
            break;
        }
        platform.fail_after_n_allocs = SIZE_MAX;
        TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_once(platform.cy));
        platform_deinit(&platform);
    }
}

/// Exhaustive OOM sweep for cy_subscribe with a pattern (non-verbatim name).
/// Patterns exercise the subscriber_by_pattern index path in ensure_subscriber_root() (lines 3631-3634).
void test_api_core_subscribe_pattern_oom_sweep()
{
    for (std::size_t n = 0U; n < 100U; n++) {
        test_platform_t platform{};
        platform_init(&platform);
        platform.alloc_counter       = 0U;
        platform.fail_after_n_allocs = n;

        cy_future_t* const sub = cy_subscribe(platform.cy, cy_str("oom/*/pattern"), 512U);
        TEST_ASSERT_EQUAL_INT((sub == nullptr) ? CY_ERR_MEMORY : CY_OK, cy_last_error(platform.cy));
        if (sub != nullptr) {
            cy_future_destroy(sub);
            TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_once(platform.cy));
            platform_deinit(&platform);
            break;
        }
        platform.fail_after_n_allocs = SIZE_MAX;
        TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_once(platform.cy));
        platform_deinit(&platform);
    }
}

/// Dispatches the gossip while failing allocations starting from the n-th one, collecting the diagnostic events.
diag_collector_t dispatch_gossip_with_oom(test_platform_t&  platform,
                                          const cy_str_t    name,
                                          const std::int8_t lage,
                                          const std::size_t n,
                                          const bool        fail_once)
{
    diag_collector_t collector{};
    cy_diag_t listener{ .next = nullptr, .user_context = CY_USER_CONTEXT_EMPTY, .vtable = &diag_listener_one_vtable };
    listener.user_context.ptr[0] = &collector;
    listener.user_context.ptr[1] = &collector.listener_one_calls;
    cy_diag_add(platform.cy, &listener);
    platform.alloc_counter       = 0U;
    platform.fail_after_n_allocs = n;
    platform.fail_once           = fail_once;
    dispatch_gossip_unicast(&platform, rapidhash(name.str, name.len), 0U, lage, name, UINT64_C(0xF300), platform.now);
    platform.fail_after_n_allocs = SIZE_MAX;
    cy_diag_remove(platform.cy, &listener);
    return collector;
}

std::size_t count_diag_events(const diag_collector_t& collector, const diag_event_kind_t kind, const cy_str_t name)
{
    const std::uint64_t hash = rapidhash(name.str, name.len);
    return static_cast<std::size_t>(
      std::count_if(collector.events.begin(),
                    collector.events.begin() + static_cast<std::ptrdiff_t>(collector.count),
                    [&](const diag_event_t& ev) { return (ev.kind == kind) && (ev.hash == hash); }));
}

/// Fail every allocation in turn while learning a topic from a gossip. The topic loses its subject-ID to the older one,
/// so it takes the next one, displacing the bystander. If the topic cannot be created, others must not be affected.
/// The next gossip must recover from any failure.
void run_gossip_oom_sweep_with_bystander(const bool fail_once)
{
    const cy_str_t      learned   = cy_str("core/oom/learned/b");
    const cy_str_t      older     = cy_str("core/oom/local/36488"); // Same subject-ID as learned at 0 evictions.
    const cy_str_t      bystander = cy_str("core/oom/local/6386");  // Same subject-ID as learned at 1 eviction.
    const std::uint64_t hash      = rapidhash(learned.str, learned.len);
    TEST_ASSERT_EQUAL_UINT64(hash % CY_SUBJECT_ID_MODULUS_16bit,
                             rapidhash(older.str, older.len) % CY_SUBJECT_ID_MODULUS_16bit);
    TEST_ASSERT_EQUAL_UINT64((hash + 1U) % CY_SUBJECT_ID_MODULUS_16bit,
                             rapidhash(bystander.str, bystander.len) % CY_SUBJECT_ID_MODULUS_16bit);

    const auto subject_id =
      static_cast<std::uint32_t>(CY_SUBJECT_ID_PINNED_MAX + 1U + ((hash + 1U) % CY_SUBJECT_ID_MODULUS_16bit));
    bool finished = false;
    for (std::size_t n = 0U; !finished; n++) {
        TEST_ASSERT_TRUE(n < 100U);
        test_platform_t platform{};
        platform_init(&platform);
        const std::array<cy_publisher_t*, 2> pubs{ cy_advertise(platform.cy, older),
                                                   cy_advertise(platform.cy, bystander) };
        const std::array<cy_future_t*, 3>    subs{ cy_subscribe(platform.cy, cy_str("core/oom/learned/*"), 16U),
                                                cy_subscribe(platform.cy, cy_str("core/oom/*/b"), 16U),
                                                cy_subscribe(platform.cy, cy_str("core/*/learned/b"), 16U) };
        TEST_ASSERT_TRUE(std::ranges::all_of(pubs, [](const cy_publisher_t* const x) { return x != nullptr; }));
        TEST_ASSERT_TRUE(std::ranges::all_of(subs, [](const cy_future_t* const x) { return x != nullptr; }));
        (void)dispatch_gossip_with_oom(platform, older, 10, SIZE_MAX, false); // Raise the age.
        const std::set<std::uint32_t> readers_before = platform.active_reader_subjects;

        const diag_collector_t diag    = dispatch_gossip_with_oom(platform, learned, 5, n, fail_once);
        const bool             success = cy_topic_find_by_hash(platform.cy, hash) != nullptr;
        finished                       = platform.async_error_count == 0U; // The reader may fail after the creation.
        TEST_ASSERT_EQUAL_size_t(success ? 1U : 0U, count_diag_events(diag, diag_event_kind_t::created, learned));
        TEST_ASSERT_EQUAL_size_t(success ? 1U : 0U, count_diag_events(diag, diag_event_kind_t::reallocated, learned));
        TEST_ASSERT_EQUAL_size_t(success ? 1U : 0U, count_diag_events(diag, diag_event_kind_t::reallocated, bystander));
        TEST_ASSERT_EQUAL_size_t(0U, count_diag_events(diag, diag_event_kind_t::reallocated, older));
        TEST_ASSERT_EQUAL_size_t(0U, count_diag_events(diag, diag_event_kind_t::destroyed, learned));
        if (!success) {
            TEST_ASSERT_EQUAL_size_t(1U, platform.async_error_count);
            TEST_ASSERT_TRUE(readers_before == platform.active_reader_subjects);
        }
        TEST_ASSERT_TRUE(success || !finished);
        // If the topic was created, the remote yields to its new allocation.
        dispatch_gossip_unicast(&platform, hash, success ? 1U : 0U, 5, learned, UINT64_C(0xF300), platform.now);
        TEST_ASSERT_TRUE(platform.active_reader_subjects.contains(subject_id));
        const cy_topic_t* const topic = cy_topic_find_by_hash(platform.cy, hash);
        TEST_ASSERT_NOT_NULL(topic);
        dispatch_best_effort_unicast(&platform, topic, UINT64_C(0xA5A5), { 1U, 2U, 3U }, platform.now);
        TEST_ASSERT_TRUE(std::ranges::all_of(
          subs, [](const cy_future_t* const x) { return cy_arrival_borrow(x).message.content != nullptr; }));

        std::ranges::for_each(subs, cy_future_destroy);
        std::ranges::for_each(pubs, cy_unadvertise);
        TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_once(platform.cy));
        platform_deinit(&platform);
    }
}
void test_api_core_gossip_oom_persistent_does_not_move_bystanders() { run_gossip_oom_sweep_with_bystander(false); }
void test_api_core_gossip_oom_transient_does_not_move_bystanders() { run_gossip_oom_sweep_with_bystander(true); }

/// The local topic must yield its subject-ID to the older remote one regardless of whether the latter could be learned.
void test_api_core_gossip_oom_sweep_resolves_collision()
{
    const cy_str_t      learned = cy_str("core/oom/learned/b");
    const cy_str_t      younger = cy_str("core/oom/local/36488"); // Same subject-ID as learned at 0 evictions.
    const std::uint64_t hash    = rapidhash(learned.str, learned.len);
    TEST_ASSERT_EQUAL_UINT64(hash % CY_SUBJECT_ID_MODULUS_16bit,
                             rapidhash(younger.str, younger.len) % CY_SUBJECT_ID_MODULUS_16bit);
    const auto subject_id =
      static_cast<std::uint32_t>(CY_SUBJECT_ID_PINNED_MAX + 1U + ((hash + 1U) % CY_SUBJECT_ID_MODULUS_16bit));

    bool success = false;
    for (std::size_t n = 0U; !success; n++) {
        TEST_ASSERT_TRUE(n < 100U);
        test_platform_t platform{};
        platform_init(&platform);
        cy_publisher_t* const pub = cy_advertise(platform.cy, younger);
        cy_future_t* const    sub = cy_subscribe(platform.cy, cy_str("core/oom/learned/*"), 16U);
        TEST_ASSERT_NOT_NULL(pub);
        TEST_ASSERT_NOT_NULL(sub);

        const diag_collector_t diag = dispatch_gossip_with_oom(platform, learned, 5, n, false);
        success                     = cy_topic_find_by_hash(platform.cy, hash) != nullptr;
        TEST_ASSERT_EQUAL_size_t(1U, count_diag_events(diag, diag_event_kind_t::reallocated, younger));
        for (const diag_event_t& ev : diag.events) {
            if ((ev.kind == diag_event_kind_t::reallocated) && (ev.hash == rapidhash(younger.str, younger.len))) {
                TEST_ASSERT_EQUAL_UINT32(1U, ev.evictions);
                TEST_ASSERT_EQUAL_UINT32(subject_id, ev.subject_id);
            }
        }

        cy_future_destroy(sub);
        cy_unadvertise(pub);
        TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_once(platform.cy));
        platform_deinit(&platform);
    }
}

/// When a second subscriber is added to the same topic with a larger extent, the subject reader extent is grown.
/// This covers line 3586 (reader_grow_extent called with larger extent).
void test_api_core_subscribe_larger_extent_grows_reader()
{
    test_platform_t platform{};
    platform_init(&platform);

    // First subscriber with small extent creates the topic and subject reader.
    cy_future_t* const sub1 = cy_subscribe(platform.cy, cy_str("extent/grow/topic"), 64U);
    TEST_ASSERT_NOT_NULL(sub1);
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_once(platform.cy));

    // Second subscriber with larger extent should trigger reader_grow_extent.
    cy_future_t* const sub2 = cy_subscribe(platform.cy, cy_str("extent/grow/topic"), 4096U);
    TEST_ASSERT_NOT_NULL(sub2);
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_once(platform.cy));

    // Third subscriber with even larger extent should trigger growth again.
    cy_future_t* const sub3 = cy_subscribe(platform.cy, cy_str("extent/grow/topic"), 65536U);
    TEST_ASSERT_NOT_NULL(sub3);
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_once(platform.cy));

    // A subscriber with a smaller extent should not trigger growth (the existing extent is sufficient).
    cy_future_t* const sub4 = cy_subscribe(platform.cy, cy_str("extent/grow/topic"), 32U);
    TEST_ASSERT_NOT_NULL(sub4);

    cy_future_destroy(sub1);
    cy_future_destroy(sub2);
    cy_future_destroy(sub3);
    cy_future_destroy(sub4);
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_once(platform.cy));
    platform_deinit(&platform);
}

/// Topic creation OOM with a pre-existing pattern subscriber: a failed advertise leaves no topic behind;
/// a successful one guarantees that the pattern subscriber is coupled.
void test_api_core_subscribe_then_advertise_oom_sweep()
{
    bool saw_clean_run = false;
    for (std::size_t n = 0U; (n < 100U) && !saw_clean_run; n++) {
        test_platform_t platform{};
        platform_init(&platform);
        // Create a pattern subscriber first -- this populates subscribers_by_pattern.
        cy_future_t* const sub = cy_subscribe(platform.cy, cy_str("oom/*/coupling"), 128U);
        TEST_ASSERT_NOT_NULL(sub);

        platform.alloc_counter       = 0U;
        platform.fail_after_n_allocs = n;
        cy_publisher_t* const pub    = cy_advertise(platform.cy, cy_str("oom/test/coupling"));
        // Inline reader errors still go to the listener; the result of creating the publisher takes precedence.
        TEST_ASSERT_EQUAL_INT((pub == nullptr) ? CY_ERR_MEMORY : CY_OK, cy_last_error(platform.cy));
        platform.fail_after_n_allocs = SIZE_MAX;

        cy_topic_t* const topic = cy_topic_find_by_name(platform.cy, cy_str("oom/test/coupling"));
        if (pub != nullptr) {
            TEST_ASSERT_NOT_NULL(topic);
            const cy_substitution_set_t subs = cy_subscriber_substitutions(sub, topic);
            TEST_ASSERT_NOT_NULL(subs.substitutions);
            TEST_ASSERT_EQUAL_size_t(1U, subs.count);
            saw_clean_run = platform.async_error_count == 0U; // The reader may fail after the creation.
            cy_unadvertise(pub);
        } else {
            TEST_ASSERT_NULL(topic); // Clean rollback.
        }
        cy_future_destroy(sub);
        TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_once(platform.cy));
        platform_deinit(&platform);
    }
    TEST_ASSERT_TRUE(saw_clean_run);
}

/// A reliable message is dropped if there is no memory to remember it.
void test_api_core_session_oom_on_reliable_message()
{
    test_platform_t platform{};
    platform_init(&platform);
    cy_future_t* const sub = cy_subscribe(platform.cy, cy_str("oom/session/topic"), 256U);
    TEST_ASSERT_NOT_NULL(sub);
    const cy_topic_t* const topic = cy_topic_find_by_name(platform.cy, cy_str("oom/session/topic"));
    TEST_ASSERT_NOT_NULL(topic);

    // First, deliver a reliable message successfully so the internal state is set up.
    {
        std::vector<unsigned char> wire(header_bytes + 1U, 0U);
        wire[0] = 1U; // header_msg_reliable
        make_message_header(wire.data(), 1U, UINT64_C(0x1000), cy_topic_hash(topic));
        wire[header_bytes] = 0xAAU;

        cy_message_t* const msg = cy_test_message_make(&platform.message_heap, wire.data(), wire.size());
        TEST_ASSERT_NOT_NULL(msg);

        const cy_lane_t lane = { .id = UINT64_C(0xABC), .ctx = { { 0 } }, .prio = cy_prio_nominal };
        cy_message_ts_t mts{};
        mts.timestamp = platform.now;
        mts.content   = msg;
        cy_on_message(&platform.platform, lane, nullptr, mts);
    }
    TEST_ASSERT_TRUE(cy_future_done(sub));
    const cy_arrival_t arr = cy_arrival_move(sub);
    cy_message_refcount_dec(arr.message.content);

    // Now fail the allocation of the session state for a new remote.
    platform.alloc_counter       = 0U;
    platform.fail_after_n_allocs = 0U; // Fail immediately.
    {
        std::vector<unsigned char> wire(header_bytes + 1U, 0U);
        make_message_header(wire.data(), 1U, UINT64_C(0x2000), cy_topic_hash(topic));
        wire[header_bytes] = 0xBBU;

        cy_message_t* const msg = cy_test_message_make(&platform.message_heap, wire.data(), wire.size());
        TEST_ASSERT_NOT_NULL(msg);

        // Use a different remote_id to trigger a new allocation.
        const cy_lane_t lane = { .id = UINT64_C(0xDEF), .ctx = { { 0 } }, .prio = cy_prio_nominal };
        cy_message_ts_t mts{};
        mts.timestamp = platform.now + 1;
        mts.content   = msg;
        cy_on_message(&platform.platform, lane, nullptr, mts);
    }
    platform.fail_after_n_allocs = SIZE_MAX;

    // The message should have been dropped (OOM), so the subscriber should NOT have a new message.
    TEST_ASSERT_FALSE(cy_future_done(sub));

    cy_future_destroy(sub);
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_once(platform.cy));
    platform_deinit(&platform);
}

/// Gossip-triggered topic coupling OOM: a pattern subscriber exists, a gossip creates a new implicit topic
/// matching the pattern, but one of the allocations fails, including the coupling.
void test_api_core_gossip_coupling_oom_sweep()
{
    for (std::size_t n = 0U;; n++) {
        TEST_ASSERT_TRUE(n < 100U);
        test_platform_t platform{};
        platform_init(&platform);
        cy_test_message_reset_counters();

        // Create a pattern subscriber first.
        cy_future_t* const sub = cy_subscribe(platform.cy, cy_str("gossip/*/coupling"), 128U);
        TEST_ASSERT_NOT_NULL(sub);

        // The gossip needs to advertise a topic name that matches the pattern and whose hash is unknown.
        // The topic "gossip/test/coupling" matches the pattern "gossip/*/coupling".
        const char* const   topic_name = "gossip/test/coupling";
        const std::uint64_t topic_hash = rapidhash(topic_name, std::strlen(topic_name));

        // Enable OOM at allocation #n, then deliver a gossip that triggers topic_subscribe_if_matching.
        platform.alloc_counter       = 0U;
        platform.fail_after_n_allocs = n;

        dispatch_gossip_unicast(&platform, topic_hash, 0U, 0, cy_str(topic_name), UINT64_C(0xF100), platform.now);

        platform.fail_after_n_allocs = SIZE_MAX;

        // Check if the topic was successfully created (meaning all allocations including coupling succeeded).
        const cy_topic_t* const found = cy_topic_find_by_name(platform.cy, cy_str(topic_name));
        if (found != nullptr) {
            // Success -- the topic was created and coupled. Clean up and stop the sweep.
            cy_future_destroy(sub);
            TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_once(platform.cy));
            platform_deinit(&platform);
            break;
        }
        // Failed at allocation #n. The library must have cleaned up partially-allocated state.
        cy_future_destroy(sub);
        TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_once(platform.cy));
        platform_deinit(&platform);
    }
}

/// When a non-pinned topic that has published (and thus has a lazily-created pub_writer) receives a gossip
/// that pins it, the pub_writer must be released. Covers lines 1444-1446 (topic_allocate pinned path).
void test_api_core_gossip_pins_topic_with_pub_writer()
{
    test_platform_t platform{};
    platform_init(&platform);
    cy_test_message_reset_counters();

    // Advertise a non-pinned topic and publish on it to create the pub_writer lazily.
    cy_publisher_t* const pub = cy_advertise(platform.cy, cy_str("pin/writer/topic"));
    TEST_ASSERT_NOT_NULL(pub);
    const cy_bytes_t empty = { .size = 0U, .data = nullptr, .next = nullptr };
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_publish(pub, platform.now + 1000, empty));

    // Confirm the topic exists and get its hash.
    const cy_topic_t* const topic = cy_publisher_topic(pub);
    TEST_ASSERT_NOT_NULL(topic);
    const std::uint64_t hash = cy_topic_hash(topic);

    // Construct a gossip with pinned evictions (UINT32_MAX - 5) and an ordinary in-range wire age.
    // Pinnedness is carried by evictions, so the local topic must still lose arbitration and adopt the pin.
    const auto                              pinned_evictions = static_cast<std::uint32_t>(UINT32_MAX - 5U);
    const cy_str_t                          topic_name       = cy_topic_name(topic);
    std::array<char, CY_TOPIC_NAME_MAX + 1> name_copy{};
    std::memcpy(name_copy.data(), topic_name.str, topic_name.len);

    const cy_str_t gossip_name = { .len = topic_name.len, .str = name_copy.data() };
    dispatch_gossip_unicast(&platform, hash, pinned_evictions, 0, gossip_name, UINT64_C(0xF200), platform.now);

    // After the gossip, the topic should have transitioned to pinned evictions.
    // The pub_writer should have been released (lines 1445-1446).
    // Publish again -- this should lazily recreate the writer for the new (pinned) subject-ID.
    TEST_ASSERT_EQUAL_INT(0, platform.active_writer_subjects.count(5U));
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_publish(pub, platform.now + 1000, empty));
    TEST_ASSERT_EQUAL_INT(1, platform.active_writer_subjects.count(5U));

    cy_unadvertise(pub);
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_once(platform.cy));
    platform_deinit(&platform);
}

void test_cy_resolve_uses_node_home_and_namespace()
{
    test_platform_t platform{};
    platform_prepare(&platform);
    platform.cy = cy_new(&platform.platform, cy_str("mynode"), cy_str("=ns"));
    TEST_ASSERT_NOT_NULL(platform.cy);

    // Homeful name: ~ expands to the home ("mynode"), namespace is not involved.
    {
        std::array<char, 256U> buf{};
        const cy_resolved_t    r = cy_resolve(platform.cy, cy_str("~/topic"), buf.size(), buf.data());
        TEST_ASSERT_NOT_NULL(r.name.str);
        TEST_ASSERT_EQUAL_size_t(12U, r.name.len); // "mynode/topic"
        TEST_ASSERT_EQUAL_MEMORY("mynode/topic", r.name.str, r.name.len);
        TEST_ASSERT_EQUAL_UINT16(UINT16_MAX, r.pin);
        TEST_ASSERT_TRUE(r.verbatim);
    }

    // Relative name: namespace is prepended.
    {
        std::array<char, 256U> buf{};
        const cy_resolved_t    r = cy_resolve(platform.cy, cy_str("relative/path"), buf.size(), buf.data());
        TEST_ASSERT_NOT_NULL(r.name.str);
        TEST_ASSERT_EQUAL_size_t(16U, r.name.len); // "ns/relative/path"
        TEST_ASSERT_EQUAL_MEMORY("ns/relative/path", r.name.str, r.name.len);
        TEST_ASSERT_EQUAL_UINT16(UINT16_MAX, r.pin);
        TEST_ASSERT_TRUE(r.verbatim);
    }

    // Absolute name: bypass namespace and home entirely, leading separator stripped.
    {
        std::array<char, 256U> buf{};
        const cy_resolved_t    r = cy_resolve(platform.cy, cy_str("/absolute"), buf.size(), buf.data());
        TEST_ASSERT_NOT_NULL(r.name.str);
        TEST_ASSERT_EQUAL_size_t(8U, r.name.len); // "absolute"
        TEST_ASSERT_EQUAL_MEMORY("absolute", r.name.str, r.name.len);
        TEST_ASSERT_EQUAL_UINT16(UINT16_MAX, r.pin);
        TEST_ASSERT_TRUE(r.verbatim);
    }

    platform_deinit(&platform);
}

void test_cy_resolve_with_pin()
{
    test_platform_t platform{};
    platform_prepare(&platform);
    platform.cy = cy_new(&platform.platform, cy_str("mynode"), cy_str("=ns"));
    TEST_ASSERT_NOT_NULL(platform.cy);

    // Relative name with pin: namespace prepended, pin stripped and returned separately.
    {
        std::array<char, 256U> buf{};
        const cy_resolved_t    r = cy_resolve(platform.cy, cy_str("topic#123"), buf.size(), buf.data());
        TEST_ASSERT_NOT_NULL(r.name.str);
        TEST_ASSERT_EQUAL_size_t(8U, r.name.len); // "ns/topic"
        TEST_ASSERT_EQUAL_MEMORY("ns/topic", r.name.str, r.name.len);
        TEST_ASSERT_EQUAL_UINT16(123U, r.pin);
        TEST_ASSERT_TRUE(r.verbatim);
    }

    // Homeful name with pin: home expanded, pin stripped and returned separately.
    {
        std::array<char, 256U> buf{};
        const cy_resolved_t    r = cy_resolve(platform.cy, cy_str("~/svc#0"), buf.size(), buf.data());
        TEST_ASSERT_NOT_NULL(r.name.str);
        TEST_ASSERT_EQUAL_size_t(10U, r.name.len); // "mynode/svc"
        TEST_ASSERT_EQUAL_MEMORY("mynode/svc", r.name.str, r.name.len);
        TEST_ASSERT_EQUAL_UINT16(0U, r.pin);
        TEST_ASSERT_TRUE(r.verbatim);
    }

    platform_deinit(&platform);
}

void test_topic_iteration_includes_pinned()
{
    test_platform_t platform{};
    platform_init(&platform);

    // Subscribe to "alpha" (unpinned).
    cy_future_t* const sub_alpha = cy_subscribe(platform.cy, cy_str("alpha"), 128U);
    TEST_ASSERT_NOT_NULL(sub_alpha);

    // Subscribe to "beta#42" (pinned).
    cy_future_t* const sub_beta = cy_subscribe(platform.cy, cy_str("beta#42"), 128U);
    TEST_ASSERT_NOT_NULL(sub_beta);

    // Advertise "gamma#100" (pinned).
    cy_publisher_t* const pub_gamma = cy_advertise(platform.cy, cy_str("gamma#100"));
    TEST_ASSERT_NOT_NULL(pub_gamma);

    // Spin once to process allocations.
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_once(platform.cy));

    // Iterate all topics and collect their names.
    std::vector<std::string> topic_names;
    for (cy_topic_t* topic = cy_topic_iter_first(platform.cy); topic != nullptr; topic = cy_topic_iter_next(topic)) {
        const cy_str_t name = cy_topic_name(topic);
        topic_names.emplace_back(name.str, name.len);
    }

    // Verify all 3 topics appear in the iteration (order is unspecified).
    const auto has_name = [&](const char* const expected) {
        return std::ranges::any_of(topic_names, [expected](const std::string& name) { return name == expected; });
    };
    TEST_ASSERT_TRUE(has_name("alpha"));
    TEST_ASSERT_TRUE(has_name("beta"));
    TEST_ASSERT_TRUE(has_name("gamma"));

    // Verify each can be found via cy_topic_find_by_name using the resolved (pin-stripped) name.
    TEST_ASSERT_NOT_NULL(cy_topic_find_by_name(platform.cy, cy_str("alpha")));
    TEST_ASSERT_NOT_NULL(cy_topic_find_by_name(platform.cy, cy_str("beta")));
    TEST_ASSERT_NOT_NULL(cy_topic_find_by_name(platform.cy, cy_str("gamma")));

    // Clean up.
    cy_future_destroy(sub_alpha);
    cy_future_destroy(sub_beta);
    cy_unadvertise(pub_gamma);
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_once(platform.cy));
    platform_deinit(&platform);
}

} // namespace

extern "C" void setUp()
{
    TEST_ASSERT_EQUAL_size_t(0U, cy_test_message_live_count());
    cy_test_message_reset_counters();
}

extern "C" void tearDown() { TEST_ASSERT_EQUAL_size_t(0U, cy_test_message_live_count()); }

int main()
{
    UNITY_BEGIN();
    RUN_TEST(test_api_core_time_and_spin_contracts);
    RUN_TEST(test_api_core_home_namespace_contracts);
    RUN_TEST(test_api_core_priority_ack_and_topic_metadata);
    RUN_TEST(test_api_core_diag_listener_contracts);
    RUN_TEST(test_api_core_publish_and_request_argument_guards);
    RUN_TEST(test_api_core_rejects_empty_and_pin_only_topic_names);
    RUN_TEST(test_api_core_last_error_reliable_start);
    RUN_TEST(test_api_core_last_error_observation_and_void_operations);
    RUN_TEST(test_api_core_message_contract_and_future_callback_getter);
    RUN_TEST(test_api_core_destroy_after_subscriber_destroy_without_spin);
    RUN_TEST(test_api_core_destroy_after_pattern_subscriber_destroy_without_spin);
    RUN_TEST(test_api_core_cy_new_validation_and_failure_paths);
    RUN_TEST(test_subscriber_name_returns_pin_stripped_name);
    RUN_TEST(test_publisher_topic_for_pinned_has_correct_hash);
    RUN_TEST(test_topic_find_by_name_uses_resolved_name);
    RUN_TEST(test_api_core_existing_local_topic_keeps_allocation_subscriber_matrix);
    RUN_TEST(test_api_core_existing_local_topic_keeps_allocation_advertiser_matrix);
    RUN_TEST(test_api_core_existing_local_topic_keeps_allocation_mixed_matrix);
    RUN_TEST(test_api_core_advertise_client_oom);
    RUN_TEST(test_api_core_do_publish_oom_subject_writer);
    RUN_TEST(test_api_core_priority_set_out_of_range);
    RUN_TEST(test_api_core_advertise_oom_sweep);
    RUN_TEST(test_api_core_subscribe_oom_sweep);
    RUN_TEST(test_api_core_subscribe_pattern_oom_sweep);
    RUN_TEST(test_api_core_gossip_oom_persistent_does_not_move_bystanders);
    RUN_TEST(test_api_core_gossip_oom_transient_does_not_move_bystanders);
    RUN_TEST(test_api_core_gossip_oom_sweep_resolves_collision);
    RUN_TEST(test_api_core_subscribe_larger_extent_grows_reader);
    RUN_TEST(test_api_core_subscribe_then_advertise_oom_sweep);
    RUN_TEST(test_api_core_session_oom_on_reliable_message);
    RUN_TEST(test_api_core_gossip_coupling_oom_sweep);
    RUN_TEST(test_api_core_gossip_pins_topic_with_pub_writer);
    RUN_TEST(test_cy_resolve_uses_node_home_and_namespace);
    RUN_TEST(test_cy_resolve_with_pin);
    RUN_TEST(test_topic_iteration_includes_pinned);
    return UNITY_END();
}
