#include <cy_platform.h>
#include <unity.h>
#include "e2e_faults.hpp"
#include "e2e_sim_net.hpp"
#include "e2e_scenario_utils.hpp"
#include "e2e_test_utils.hpp"
#include "message.h"
#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace {

constexpr std::uint8_t header_msg_rel = 1U;
constexpr std::uint8_t header_msg_ack = 2U;

constexpr cy_us_t step_us          = 5'000;
constexpr cy_us_t ack_timeout_us   = 20'000;
constexpr cy_us_t publish_deadline = 260'000;
constexpr cy_us_t future_wait_us   = 800'000;

using e2e::arrival_capture_t;
using e2e::arrival_sample_t;
using e2e::on_arrival_capture;

bool is_rel_a_to_b(const e2e::frame_info_t& frame)
{
    return (frame.source == e2e::sim_node_a) && (frame.destination == e2e::sim_node_b) &&
           (frame.header_type == header_msg_rel);
}

bool is_ack_b_to_a(const e2e::frame_info_t& frame)
{
    return (frame.source == e2e::sim_node_b) && (frame.destination == e2e::sim_node_a) &&
           (frame.header_type == header_msg_ack);
}

bool frame_payload_parse(const e2e::frame_info_t& frame, e2e::app_payload_t& out)
{
    if (frame.header_type != header_msg_rel) {
        return false;
    }
    return e2e::app_payload_unpack(frame.payload, out);
}

cy_publisher_t* make_publisher(e2e::sim_net_t& net, const char* const topic_name)
{
    cy_publisher_t* const pub = cy_advertise(e2e::sim_net_cy(net, e2e::sim_node_a), cy_str(topic_name));
    TEST_ASSERT_NOT_NULL(pub);
    cy_ack_timeout_set(pub, ack_timeout_us, 0);
    return pub;
}

cy_future_t* make_subscriber(e2e::sim_net_t& net, const char* const topic_name, arrival_capture_t& capture)
{
    cy_future_t* const sub = cy_subscribe(e2e::sim_net_cy(net, e2e::sim_node_b), cy_str(topic_name), 64U);
    TEST_ASSERT_NOT_NULL(sub);

    cy_user_context_t ctx = CY_USER_CONTEXT_EMPTY;
    ctx.ptr[0]            = &capture;
    cy_future_context_set(sub, ctx);
    cy_future_callback_set(sub, on_arrival_capture);
    return sub;
}

cy_future_t* publish_reliable(cy_publisher_t* const pub,
                              const std::uint32_t   pub_id,
                              const std::uint64_t   app_seq,
                              const cy_us_t         now,
                              const cy_us_t         deadline_offset = publish_deadline)
{
    const auto       payload = e2e::app_payload_pack(pub_id, app_seq);
    const cy_bytes_t msg     = { .size = payload.size(), .data = payload.data(), .next = nullptr };
    return cy_publish_reliable(pub, now + deadline_offset, msg);
}

std::vector<std::uint64_t> sequences_for(const arrival_capture_t& capture, const std::uint32_t pub_id)
{
    std::vector<std::uint64_t> out{};
    for (const arrival_sample_t& sample : capture.samples) {
        if (sample.publisher_id == pub_id) {
            out.push_back(sample.sequence);
        }
    }
    return out;
}

void assert_unordered_complete_unique(const arrival_capture_t& capture,
                                      const std::uint32_t      pub_id,
                                      const std::uint64_t      first,
                                      const std::uint64_t      last)
{
    std::vector<std::uint64_t> actual = sequences_for(capture, pub_id);
    std::ranges::sort(actual);

    std::vector<std::uint64_t> expected{};
    for (std::uint64_t s = first; s <= last; s++) {
        expected.push_back(s);
    }

    TEST_ASSERT_EQUAL_size_t(expected.size(), actual.size());
    for (std::size_t i = 0U; i < expected.size(); i++) {
        TEST_ASSERT_EQUAL_UINT64(expected.at(i), actual.at(i));
    }
}

void assert_unordered_unique_only(const arrival_capture_t& capture, const std::uint32_t pub_id)
{
    const std::vector<std::uint64_t>  actual = sequences_for(capture, pub_id);
    std::unordered_set<std::uint64_t> unique{};
    for (const std::uint64_t s : actual) {
        TEST_ASSERT_TRUE(unique.insert(s).second);
    }
}

void test_api_pubsub_e2e_b01_drop_first_data_frame_for_each_message()
{
    std::unordered_set<std::uint64_t> dropped{};
    e2e::fault_plan_t                 faults{};
    e2e::fault_plan_add_drop(faults, [&](const e2e::frame_info_t& frame) {
        return is_rel_a_to_b(frame) && frame.has_tag && dropped.insert(frame.tag).second;
    });

    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK,
                          e2e::sim_net_init(net, static_cast<std::uint32_t>(CY_SUBJECT_ID_MODULUS_16bit), 0xB01U));
    e2e::sim_net_faults_set(net, &faults);
    cy_us_t now = 0;

    cy_publisher_t* const pub = make_publisher(net, "e2e/b01/topic");
    arrival_capture_t     capture{};
    cy_future_t* const    sub = make_subscriber(net, "e2e/b01/topic", capture);

    std::vector<cy_future_t*> futures{};
    e2e::set_now(net, now);
    for (std::uint64_t seq = 1U; seq <= 10U; seq++) {
        cy_future_t* const fut = publish_reliable(pub, 201U, seq, now, 350'000);
        TEST_ASSERT_NOT_NULL(fut);
        futures.push_back(fut);
    }

    TEST_ASSERT_TRUE(e2e::wait_all_futures(net, now, futures, future_wait_us, step_us));
    e2e::drive_for(net, now, 120'000, step_us);

    TEST_ASSERT_EQUAL_size_t(0U, capture.malformed);
    assert_unordered_complete_unique(capture, 201U, 1U, 10U);
    e2e::assert_future_error(futures, CY_OK);

    e2e::cleanup_case(net, now, futures, { sub }, { pub }, step_us, 40'000, 20'000U);
}

void test_api_pubsub_e2e_b02_drop_every_nth_data_frame()
{
    std::size_t       counter = 0U;
    e2e::fault_plan_t faults{};
    e2e::fault_plan_add_drop(faults, [&](const e2e::frame_info_t& frame) {
        if (!is_rel_a_to_b(frame)) {
            return false;
        }
        const bool drop = (counter % 4U) == 0U;
        counter++;
        return drop;
    });

    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK,
                          e2e::sim_net_init(net, static_cast<std::uint32_t>(CY_SUBJECT_ID_MODULUS_16bit), 0xB02U));
    e2e::sim_net_faults_set(net, &faults);
    cy_us_t now = 0;

    cy_publisher_t* const pub = make_publisher(net, "e2e/b02/topic");
    arrival_capture_t     capture{};
    cy_future_t* const    sub = make_subscriber(net, "e2e/b02/topic", capture);

    std::vector<cy_future_t*> futures{};
    e2e::set_now(net, now);
    for (std::uint64_t seq = 1U; seq <= 10U; seq++) {
        cy_future_t* const fut = publish_reliable(pub, 202U, seq, now, 350'000);
        TEST_ASSERT_NOT_NULL(fut);
        futures.push_back(fut);
    }

    TEST_ASSERT_TRUE(e2e::wait_all_futures(net, now, futures, future_wait_us, step_us));
    e2e::drive_for(net, now, 120'000, step_us);

    TEST_ASSERT_EQUAL_size_t(0U, capture.malformed);
    assert_unordered_complete_unique(capture, 202U, 1U, 10U);
    e2e::assert_future_error(futures, CY_OK);

    e2e::cleanup_case(net, now, futures, { sub }, { pub }, step_us, 40'000, 20'000U);
}

void test_api_pubsub_e2e_b03_mid_stream_burst_data_loss_window()
{
    constexpr cy_us_t drop_window_begin = 40'000;
    constexpr cy_us_t drop_window_end   = 120'000;

    e2e::fault_plan_t faults{};
    e2e::fault_plan_add_drop(faults, [&](const e2e::frame_info_t& frame) {
        return is_rel_a_to_b(frame) && (frame.send_time >= drop_window_begin) && (frame.send_time <= drop_window_end);
    });

    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK,
                          e2e::sim_net_init(net, static_cast<std::uint32_t>(CY_SUBJECT_ID_MODULUS_16bit), 0xB03U));
    e2e::sim_net_faults_set(net, &faults);
    cy_us_t now = 0;

    cy_publisher_t* const pub = make_publisher(net, "e2e/b03/topic");
    arrival_capture_t     capture{};
    cy_future_t* const    sub = make_subscriber(net, "e2e/b03/topic", capture);

    std::vector<cy_future_t*> futures{};
    for (std::uint64_t seq = 1U; seq <= 10U; seq++) {
        e2e::set_now(net, now);
        cy_future_t* const fut = publish_reliable(pub, 203U, seq, now, 450'000);
        TEST_ASSERT_NOT_NULL(fut);
        futures.push_back(fut);
        e2e::drive_for(net, now, 15'000, step_us);
    }

    TEST_ASSERT_TRUE(e2e::wait_all_futures(net, now, futures, future_wait_us, step_us));
    e2e::drive_for(net, now, 140'000, step_us);

    TEST_ASSERT_EQUAL_size_t(0U, capture.malformed);
    assert_unordered_complete_unique(capture, 203U, 1U, 10U);
    e2e::assert_future_error(futures, CY_OK);

    e2e::cleanup_case(net, now, futures, { sub }, { pub }, step_us, 40'000, 20'000U);
}

void test_api_pubsub_e2e_b04_drop_first_ack_for_each_message()
{
    std::unordered_set<std::uint64_t> dropped{};
    e2e::fault_plan_t                 faults{};
    e2e::fault_plan_add_drop(faults, [&](const e2e::frame_info_t& frame) {
        return is_ack_b_to_a(frame) && frame.has_tag && dropped.insert(frame.tag).second;
    });

    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK,
                          e2e::sim_net_init(net, static_cast<std::uint32_t>(CY_SUBJECT_ID_MODULUS_16bit), 0xB04U));
    e2e::sim_net_faults_set(net, &faults);
    cy_us_t now = 0;

    cy_publisher_t* const pub = make_publisher(net, "e2e/b04/topic");
    arrival_capture_t     capture{};
    cy_future_t* const    sub = make_subscriber(net, "e2e/b04/topic", capture);

    std::vector<cy_future_t*> futures{};
    e2e::set_now(net, now);
    for (std::uint64_t seq = 1U; seq <= 10U; seq++) {
        cy_future_t* const fut = publish_reliable(pub, 204U, seq, now, 350'000);
        TEST_ASSERT_NOT_NULL(fut);
        futures.push_back(fut);
    }

    TEST_ASSERT_TRUE(e2e::wait_all_futures(net, now, futures, future_wait_us, step_us));
    e2e::drive_for(net, now, 140'000, step_us);

    TEST_ASSERT_EQUAL_size_t(0U, capture.malformed);
    assert_unordered_complete_unique(capture, 204U, 1U, 10U);
    assert_unordered_unique_only(capture, 204U);
    e2e::assert_future_error(futures, CY_OK);

    e2e::cleanup_case(net, now, futures, { sub }, { pub }, step_us, 40'000, 20'000U);
}

void test_api_pubsub_e2e_b05_drop_acks_for_first_k_retry_cycles_then_recover()
{
    constexpr std::size_t                          k = 2U;
    std::unordered_map<std::uint64_t, std::size_t> ack_attempts{};

    e2e::fault_plan_t faults{};
    e2e::fault_plan_add_drop(faults, [&](const e2e::frame_info_t& frame) {
        if (!is_ack_b_to_a(frame) || !frame.has_tag) {
            return false;
        }
        std::size_t& attempts = ack_attempts[frame.tag];
        const bool   drop     = attempts < k;
        attempts++;
        return drop;
    });

    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK,
                          e2e::sim_net_init(net, static_cast<std::uint32_t>(CY_SUBJECT_ID_MODULUS_16bit), 0xB05U));
    e2e::sim_net_faults_set(net, &faults);
    cy_us_t now = 0;

    cy_publisher_t* const pub = make_publisher(net, "e2e/b05/topic");
    arrival_capture_t     capture{};
    cy_future_t* const    sub = make_subscriber(net, "e2e/b05/topic", capture);

    std::vector<cy_future_t*> futures{};
    e2e::set_now(net, now);
    for (std::uint64_t seq = 1U; seq <= 8U; seq++) {
        cy_future_t* const fut = publish_reliable(pub, 205U, seq, now, 500'000);
        TEST_ASSERT_NOT_NULL(fut);
        futures.push_back(fut);
    }

    TEST_ASSERT_TRUE(e2e::wait_all_futures(net, now, futures, future_wait_us, step_us));
    e2e::drive_for(net, now, 140'000, step_us);

    TEST_ASSERT_EQUAL_size_t(0U, capture.malformed);
    assert_unordered_complete_unique(capture, 205U, 1U, 8U);
    assert_unordered_unique_only(capture, 205U);
    e2e::assert_future_error(futures, CY_OK);

    e2e::cleanup_case(net, now, futures, { sub }, { pub }, step_us, 40'000, 20'000U);
}

void test_api_pubsub_e2e_b06_mixed_data_and_ack_loss_pattern()
{
    std::unordered_map<std::uint64_t, std::uint64_t> seq_by_tag{};
    std::unordered_set<std::uint64_t>                dropped_data{};
    std::unordered_set<std::uint64_t>                dropped_ack{};

    e2e::fault_plan_t faults{};
    e2e::fault_plan_add_drop(faults, [&](const e2e::frame_info_t& frame) {
        if (is_rel_a_to_b(frame) && frame.has_tag) {
            e2e::app_payload_t payload{};
            if (!frame_payload_parse(frame, payload)) {
                return false;
            }
            seq_by_tag[frame.tag] = payload.sequence;
            if (((payload.sequence % 2U) == 0U) && dropped_data.insert(frame.tag).second) {
                return true;
            }
        }
        if (is_ack_b_to_a(frame) && frame.has_tag) {
            const auto it = seq_by_tag.find(frame.tag);
            if ((it != seq_by_tag.end()) && ((it->second % 2U) != 0U) && dropped_ack.insert(frame.tag).second) {
                return true;
            }
        }
        return false;
    });

    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK,
                          e2e::sim_net_init(net, static_cast<std::uint32_t>(CY_SUBJECT_ID_MODULUS_16bit), 0xB06U));
    e2e::sim_net_faults_set(net, &faults);
    cy_us_t now = 0;

    cy_publisher_t* const pub = make_publisher(net, "e2e/b06/topic");
    arrival_capture_t     capture{};
    cy_future_t* const    sub = make_subscriber(net, "e2e/b06/topic", capture);

    std::vector<cy_future_t*> futures{};
    e2e::set_now(net, now);
    for (std::uint64_t seq = 1U; seq <= 10U; seq++) {
        cy_future_t* const fut = publish_reliable(pub, 206U, seq, now, 420'000);
        TEST_ASSERT_NOT_NULL(fut);
        futures.push_back(fut);
    }

    TEST_ASSERT_TRUE(e2e::wait_all_futures(net, now, futures, future_wait_us, step_us));
    e2e::drive_for(net, now, 140'000, step_us);

    TEST_ASSERT_EQUAL_size_t(0U, capture.malformed);
    assert_unordered_complete_unique(capture, 206U, 1U, 10U);
    assert_unordered_unique_only(capture, 206U);
    e2e::assert_future_error(futures, CY_OK);

    e2e::cleanup_case(net, now, futures, { sub }, { pub }, step_us, 40'000, 20'000U);
}

void test_api_pubsub_e2e_b07_one_way_partition_a_to_b_then_heal_before_deadlines()
{
    constexpr cy_us_t partition_end = 120'000;

    e2e::fault_plan_t faults{};
    e2e::fault_plan_add_drop(faults, [&](const e2e::frame_info_t& frame) {
        return (frame.source == e2e::sim_node_a) && (frame.destination == e2e::sim_node_b) &&
               (frame.send_time <= partition_end);
    });

    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK,
                          e2e::sim_net_init(net, static_cast<std::uint32_t>(CY_SUBJECT_ID_MODULUS_16bit), 0xB07U));
    e2e::sim_net_faults_set(net, &faults);
    cy_us_t now = 0;

    cy_publisher_t* const pub = make_publisher(net, "e2e/b07/topic");
    arrival_capture_t     capture{};
    cy_future_t* const    sub = make_subscriber(net, "e2e/b07/topic", capture);

    std::vector<cy_future_t*> futures{};
    e2e::set_now(net, now);
    for (std::uint64_t seq = 1U; seq <= 8U; seq++) {
        cy_future_t* const fut = publish_reliable(pub, 207U, seq, now, 420'000);
        TEST_ASSERT_NOT_NULL(fut);
        futures.push_back(fut);
    }

    TEST_ASSERT_TRUE(e2e::wait_all_futures(net, now, futures, future_wait_us, step_us));
    e2e::drive_for(net, now, 140'000, step_us);

    TEST_ASSERT_EQUAL_size_t(0U, capture.malformed);
    assert_unordered_complete_unique(capture, 207U, 1U, 8U);
    assert_unordered_unique_only(capture, 207U);
    e2e::assert_future_error(futures, CY_OK);

    e2e::cleanup_case(net, now, futures, { sub }, { pub }, step_us, 40'000, 20'000U);
}

void test_api_pubsub_e2e_b08_one_way_partition_b_to_a_ack_blackout_then_heal()
{
    constexpr cy_us_t partition_end = 120'000;

    e2e::fault_plan_t faults{};
    e2e::fault_plan_add_drop(faults, [&](const e2e::frame_info_t& frame) {
        return is_ack_b_to_a(frame) && (frame.send_time <= partition_end);
    });

    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK,
                          e2e::sim_net_init(net, static_cast<std::uint32_t>(CY_SUBJECT_ID_MODULUS_16bit), 0xB08U));
    e2e::sim_net_faults_set(net, &faults);
    cy_us_t now = 0;

    cy_publisher_t* const pub = make_publisher(net, "e2e/b08/topic");
    arrival_capture_t     capture{};
    cy_future_t* const    sub = make_subscriber(net, "e2e/b08/topic", capture);

    std::vector<cy_future_t*> futures{};
    e2e::set_now(net, now);
    for (std::uint64_t seq = 1U; seq <= 8U; seq++) {
        cy_future_t* const fut = publish_reliable(pub, 208U, seq, now, 420'000);
        TEST_ASSERT_NOT_NULL(fut);
        futures.push_back(fut);
    }

    TEST_ASSERT_TRUE(e2e::wait_all_futures(net, now, futures, future_wait_us, step_us));
    e2e::drive_for(net, now, 140'000, step_us);

    TEST_ASSERT_EQUAL_size_t(0U, capture.malformed);
    assert_unordered_complete_unique(capture, 208U, 1U, 8U);
    assert_unordered_unique_only(capture, 208U);
    e2e::assert_future_error(futures, CY_OK);

    e2e::cleanup_case(net, now, futures, { sub }, { pub }, step_us, 40'000, 20'000U);
}

void test_api_pubsub_e2e_b09_full_partition_interval_then_heal_within_deadlines()
{
    constexpr cy_us_t partition_end = 120'000;

    e2e::fault_plan_t faults{};
    e2e::fault_plan_add_drop(faults, [&](const e2e::frame_info_t& frame) { return frame.send_time <= partition_end; });

    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK,
                          e2e::sim_net_init(net, static_cast<std::uint32_t>(CY_SUBJECT_ID_MODULUS_16bit), 0xB09U));
    e2e::sim_net_faults_set(net, &faults);
    cy_us_t now = 0;

    cy_publisher_t* const pub = make_publisher(net, "e2e/b09/topic");
    arrival_capture_t     capture{};
    cy_future_t* const    sub = make_subscriber(net, "e2e/b09/topic", capture);

    std::vector<cy_future_t*> futures{};
    e2e::set_now(net, now);
    for (std::uint64_t seq = 1U; seq <= 8U; seq++) {
        cy_future_t* const fut = publish_reliable(pub, 209U, seq, now, 420'000);
        TEST_ASSERT_NOT_NULL(fut);
        futures.push_back(fut);
    }

    TEST_ASSERT_TRUE(e2e::wait_all_futures(net, now, futures, future_wait_us, step_us));
    e2e::drive_for(net, now, 140'000, step_us);

    TEST_ASSERT_EQUAL_size_t(0U, capture.malformed);
    assert_unordered_complete_unique(capture, 209U, 1U, 8U);
    assert_unordered_unique_only(capture, 209U);
    e2e::assert_future_error(futures, CY_OK);

    e2e::cleanup_case(net, now, futures, { sub }, { pub }, step_us, 40'000, 20'000U);
}

void test_api_pubsub_e2e_b10_partition_longer_than_deadline_expected_failures()
{
    constexpr cy_us_t partition_end = 300'000;

    e2e::fault_plan_t faults{};
    e2e::fault_plan_add_drop(faults, [&](const e2e::frame_info_t& frame) { return frame.send_time <= partition_end; });

    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK,
                          e2e::sim_net_init(net, static_cast<std::uint32_t>(CY_SUBJECT_ID_MODULUS_16bit), 0xB10U));
    e2e::sim_net_faults_set(net, &faults);
    cy_us_t now = 0;

    cy_publisher_t* const pub = make_publisher(net, "e2e/b10/topic");
    arrival_capture_t     capture{};
    cy_future_t* const    sub = make_subscriber(net, "e2e/b10/topic", capture);

    std::vector<cy_future_t*> futures{};
    e2e::set_now(net, now);
    for (std::uint64_t seq = 1U; seq <= 6U; seq++) {
        cy_future_t* const fut = publish_reliable(pub, 210U, seq, now, 120'000);
        TEST_ASSERT_NOT_NULL(fut);
        futures.push_back(fut);
    }

    TEST_ASSERT_TRUE(e2e::wait_all_futures(net, now, futures, future_wait_us, step_us));
    e2e::drive_for(net, now, 60'000, step_us);

    TEST_ASSERT_EQUAL_size_t(0U, capture.malformed);
    TEST_ASSERT_TRUE(sequences_for(capture, 210U).empty());
    e2e::assert_future_error(futures, CY_ERR_DELIVERY);

    e2e::cleanup_case(net, now, futures, { sub }, { pub }, step_us, 40'000, 20'000U);
}

void test_api_pubsub_e2e_b11_late_ack_after_failure_does_not_resurrect_future()
{
    constexpr cy_us_t ack_delay = 220'000;

    e2e::fault_plan_t faults{};
    e2e::fault_plan_add_delay(faults, ack_delay, [](const e2e::frame_info_t& frame) { return is_ack_b_to_a(frame); });

    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK,
                          e2e::sim_net_init(net, static_cast<std::uint32_t>(CY_SUBJECT_ID_MODULUS_16bit), 0xB11U));
    e2e::sim_net_faults_set(net, &faults);
    cy_us_t now = 0;

    cy_publisher_t* const pub = make_publisher(net, "e2e/b11/topic");
    arrival_capture_t     capture{};
    cy_future_t* const    sub = make_subscriber(net, "e2e/b11/topic", capture);

    e2e::set_now(net, now);
    cy_future_t* const fut = publish_reliable(pub, 211U, 1U, now, 60'000);
    TEST_ASSERT_NOT_NULL(fut);

    const std::vector<cy_future_t*> futures = { fut };
    TEST_ASSERT_TRUE(e2e::wait_all_futures(net, now, futures, future_wait_us, step_us));
    TEST_ASSERT_TRUE(cy_future_done(fut));
    TEST_ASSERT_EQUAL_INT(CY_ERR_DELIVERY, cy_future_error(fut));

    e2e::drive_for(net, now, 320'000, step_us);
    TEST_ASSERT_TRUE(cy_future_done(fut));
    TEST_ASSERT_EQUAL_INT(CY_ERR_DELIVERY, cy_future_error(fut));

    TEST_ASSERT_EQUAL_size_t(0U, capture.malformed);
    assert_unordered_complete_unique(capture, 211U, 1U, 1U);
    assert_unordered_unique_only(capture, 211U);

    e2e::cleanup_case(net, now, futures, { sub }, { pub }, step_us, 40'000, 20'000U);
}

void test_api_pubsub_e2e_b12_transient_ack_send_media_failures_on_receiver_side_modeled_as_ack_egress_loss()
{
    constexpr std::size_t drop_first_acks = 8U;
    std::size_t           ack_seen        = 0U;

    e2e::fault_plan_t faults{};
    e2e::fault_plan_add_drop(faults, [&](const e2e::frame_info_t& frame) {
        if (!is_ack_b_to_a(frame)) {
            return false;
        }
        const bool drop = ack_seen < drop_first_acks;
        ack_seen++;
        return drop;
    });

    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK,
                          e2e::sim_net_init(net, static_cast<std::uint32_t>(CY_SUBJECT_ID_MODULUS_16bit), 0xB12U));
    e2e::sim_net_faults_set(net, &faults);
    cy_us_t now = 0;

    cy_publisher_t* const pub = make_publisher(net, "e2e/b12/topic");
    arrival_capture_t     capture{};
    cy_future_t* const    sub = make_subscriber(net, "e2e/b12/topic", capture);

    std::vector<cy_future_t*> futures{};
    e2e::set_now(net, now);
    for (std::uint64_t seq = 1U; seq <= 8U; seq++) {
        cy_future_t* const fut = publish_reliable(pub, 212U, seq, now, 450'000);
        TEST_ASSERT_NOT_NULL(fut);
        futures.push_back(fut);
    }

    TEST_ASSERT_TRUE(e2e::wait_all_futures(net, now, futures, future_wait_us, step_us));
    e2e::drive_for(net, now, 160'000, step_us);

    TEST_ASSERT_EQUAL_size_t(0U, capture.malformed);
    TEST_ASSERT_EQUAL_size_t(drop_first_acks, std::min<std::size_t>(ack_seen, drop_first_acks));
    assert_unordered_complete_unique(capture, 212U, 1U, 8U);
    assert_unordered_unique_only(capture, 212U);
    e2e::assert_future_error(futures, CY_OK);

    e2e::cleanup_case(net, now, futures, { sub }, { pub }, step_us, 40'000, 20'000U);
}

// The first message is retransmitted after so many newer ones that the subscriber no longer remembers if it was
// received. It must not be delivered twice, and if it has not been delivered, the publisher must know.
void test_api_pubsub_e2e_b15_late_retransmission_is_refused()
{
    constexpr std::uint64_t message_count = 2'000U; // Must exceed the log of the subscriber.
    for (const bool lose_ack : { false, true }) {
        bool              dropped = false;
        std::uint64_t     tag     = 0U;
        std::size_t       retries = 0U;
        e2e::fault_plan_t faults{};
        e2e::fault_plan_add_drop(faults, [&](const e2e::frame_info_t& frame) {
            retries += (dropped && is_rel_a_to_b(frame) && (frame.tag == tag)) ? 1U : 0U;
            const bool drop = !dropped && (lose_ack ? is_ack_b_to_a(frame) : is_rel_a_to_b(frame));
            tag             = drop ? frame.tag : tag;
            dropped         = dropped || drop;
            return drop;
        });

        e2e::sim_net_t net{};
        TEST_ASSERT_EQUAL_INT(CY_OK,
                              e2e::sim_net_init(net, static_cast<std::uint32_t>(CY_SUBJECT_ID_MODULUS_16bit), 0xB15U));
        e2e::sim_net_faults_set(net, &faults);
        cy_us_t now = 0;

        cy_publisher_t* const pub = make_publisher(net, "e2e/b15/topic");
        arrival_capture_t     capture{};
        cy_future_t* const    sub = make_subscriber(net, "e2e/b15/topic", capture);

        std::vector<cy_future_t*> futures{};
        e2e::set_now(net, now);
        for (std::uint64_t seq = 0U; seq < message_count; seq++) {
            futures.push_back(publish_reliable(pub, 215U, seq, now));
            TEST_ASSERT_NOT_NULL(futures.back());
        }
        TEST_ASSERT_TRUE(e2e::wait_all_futures(net, now, futures, future_wait_us, step_us));
        e2e::drive_for(net, now, 120'000, step_us);

        TEST_ASSERT_TRUE(retries > 0U);
        assert_unordered_complete_unique(capture, 215U, lose_ack ? 0U : 1U, message_count - 1U);
        TEST_ASSERT_EQUAL_INT(CY_ERR_DELIVERY, cy_future_error(futures.at(0)));
        for (std::size_t i = 1U; i < futures.size(); i++) {
            TEST_ASSERT_EQUAL_INT(CY_OK, cy_future_error(futures.at(i)));
        }

        e2e::cleanup_case(net, now, futures, { sub }, { pub }, step_us, 40'000, 20'000U);
    }
}

// The interval between the attempts grows up to a limit, and the attempts continue until the deadline.
void check_retransmission_interval_limit(const cy_us_t max_interval, const bool is_default)
{
    constexpr cy_us_t step           = ack_timeout_us; // All events are aligned with the steps, so there is no lag.
    std::size_t       ramp_intervals = 0U;
    cy_us_t           ramp_duration  = 0;
    for (cy_us_t interval = ack_timeout_us; interval < max_interval; interval *= 2) {
        ramp_intervals++;
        ramp_duration += interval;
    }
    // The second deadline leaves exactly enough time for the last attempt, the first one is short of it.
    for (const cy_us_t deadline : { ramp_duration + (max_interval * 4) - 1, ramp_duration + (max_interval * 4) }) {
        std::vector<cy_us_t> attempts{};
        std::vector<cy_us_t> tx_deadlines{};
        e2e::fault_plan_t    faults{};
        e2e::fault_plan_add_drop(faults, [&](const e2e::frame_info_t& frame) {
            if (is_rel_a_to_b(frame)) {
                attempts.push_back(frame.send_time);
                tx_deadlines.push_back(frame.deadline);
            }
            return is_rel_a_to_b(frame);
        });

        e2e::sim_net_t net{};
        TEST_ASSERT_EQUAL_INT(CY_OK,
                              e2e::sim_net_init(net, static_cast<std::uint32_t>(CY_SUBJECT_ID_MODULUS_16bit), 0xB16U));
        e2e::sim_net_faults_set(net, &faults);
        cy_us_t now = 0;

        cy_publisher_t* const pub = make_publisher(net, "e2e/b16/topic");
        arrival_capture_t     capture{};
        cy_future_t* const    sub = make_subscriber(net, "e2e/b16/topic", capture);
        if (!is_default) {
            cy_ack_timeout_set(pub, ack_timeout_us, max_interval);
        }

        e2e::set_now(net, now);
        cy_future_t* const fut = publish_reliable(pub, 216U, 1U, now, deadline);
        TEST_ASSERT_NOT_NULL(fut);
        cy_ack_timeout_set(pub, ack_timeout_us, is_default ? 1 : INT64_MAX); // The pending message is not affected.
        while (now < deadline) {
            TEST_ASSERT_FALSE(cy_future_done(fut));
            TEST_ASSERT_EQUAL_INT(CY_OK, cy_future_error(fut)); // In particular, no false scheduler lag errors.
            e2e::drive_for(net, now, step, step);
            e2e::sim_net_clear_captures(net);
        }
        e2e::drive_for(net, now, step * 2, step);
        TEST_ASSERT_TRUE(cy_future_done(fut));
        TEST_ASSERT_EQUAL_INT(CY_ERR_DELIVERY, cy_future_error(fut));

        const std::size_t full_intervals = (deadline == (ramp_duration + (max_interval * 4))) ? 3U : 2U;
        TEST_ASSERT_EQUAL_size_t(1U + ramp_intervals + full_intervals, attempts.size());
        cy_us_t expected = ack_timeout_us;
        for (std::size_t i = 1U; i < attempts.size(); i++) {
            TEST_ASSERT_EQUAL_INT64(expected, attempts.at(i) - attempts.at(i - 1U));
            TEST_ASSERT_EQUAL_INT64(attempts.at(i), tx_deadlines.at(i - 1U)); // Aborted when the next one is due.
            expected = std::min(expected * 2, max_interval);
        }
        TEST_ASSERT_EQUAL_INT64(deadline, tx_deadlines.back()); // The last one can take all of the remaining time.

        e2e::cleanup_case(net, now, { fut }, { sub }, { pub }, step_us, 40'000, 20'000U);
    }
}

void test_api_pubsub_e2e_b16_retransmission_interval_is_limited()
{
    check_retransmission_interval_limit(30'000'000, true);
    check_retransmission_interval_limit(1'000'000, false);
    check_retransmission_interval_limit(100'000'000, false);
}

// If there is no time for another attempt, the first one can take all of the time.
void test_api_pubsub_e2e_b19_single_attempt_is_not_aborted_early()
{
    for (const cy_us_t deadline : { ack_timeout_us / 2, ack_timeout_us * 2, (ack_timeout_us * 3) - 1 }) {
        std::vector<cy_us_t> tx_deadlines{};
        e2e::fault_plan_t    faults{};
        e2e::fault_plan_add_drop(faults, [&](const e2e::frame_info_t& frame) {
            if (is_rel_a_to_b(frame)) {
                tx_deadlines.push_back(frame.deadline);
            }
            return false;
        });
        e2e::sim_net_t net{};
        TEST_ASSERT_EQUAL_INT(CY_OK,
                              e2e::sim_net_init(net, static_cast<std::uint32_t>(CY_SUBJECT_ID_MODULUS_16bit), 0xB19U));
        e2e::sim_net_faults_set(net, &faults);
        cy_us_t now = 0;

        cy_publisher_t* const pub = make_publisher(net, "e2e/b19/topic");
        arrival_capture_t     capture{};
        cy_future_t* const    sub = make_subscriber(net, "e2e/b19/topic", capture);

        e2e::set_now(net, now);
        cy_future_t* const fut = publish_reliable(pub, 219U, 1U, now, deadline);
        TEST_ASSERT_NOT_NULL(fut);
        TEST_ASSERT_EQUAL_size_t(1U, tx_deadlines.size());
        TEST_ASSERT_EQUAL_INT64(now + deadline, tx_deadlines.front());

        e2e::cleanup_case(net, now, { fut }, { sub }, { pub }, step_us, 40'000, 20'000U);
    }
}

// The connectivity is lost right after the subscriber received the message but before the publisher received the ACK.
// The message must not be delivered twice when the connectivity is restored, even if it takes several minutes.
void test_api_pubsub_e2e_b17_no_duplicates_after_long_outage()
{
    constexpr cy_us_t step     = 50'000;
    constexpr cy_us_t outage   = 540'000'000;
    constexpr cy_us_t deadline = 900'000'000;
    for (const cy_us_t reordering_window : { INT64_C(-1), INT64_C(0), INT64_C(100'000) }) {
        std::size_t       delivered = 0U;
        e2e::fault_plan_t faults{};
        e2e::fault_plan_add_drop(faults, [&](const e2e::frame_info_t& frame) {
            const bool drop = (frame.send_time < outage) && (is_ack_b_to_a(frame) || (delivered > 0U));
            delivered += (!drop && is_rel_a_to_b(frame)) ? 1U : 0U;
            return drop;
        });

        e2e::sim_net_t net{};
        TEST_ASSERT_EQUAL_INT(CY_OK,
                              e2e::sim_net_init(net, static_cast<std::uint32_t>(CY_SUBJECT_ID_MODULUS_16bit), 0xB17U));
        e2e::sim_net_faults_set(net, &faults);
        cy_us_t now = 0;

        cy_publisher_t* const pub = make_publisher(net, "e2e/b17/topic");
        cy_t* const           cy  = e2e::sim_net_cy(net, e2e::sim_node_b);
        cy_future_t* const    sub = (reordering_window < 0)
                                      ? cy_subscribe(cy, cy_str("e2e/b17/topic"), 64U)
                                      : cy_subscribe_ordered(cy, cy_str("e2e/b17/topic"), 64U, reordering_window);
        TEST_ASSERT_NOT_NULL(sub);

        e2e::set_now(net, now);
        cy_future_t* const fut = publish_reliable(pub, 217U, 1U, now, deadline);
        TEST_ASSERT_NOT_NULL(fut);
        while ((now < deadline) && !cy_future_done(fut)) {
            e2e::drive_for(net, now, step, step);
            e2e::sim_net_clear_captures(net);
        }
        e2e::drive_for(net, now, step * 10, step);
        TEST_ASSERT_TRUE(now > outage);
        TEST_ASSERT_TRUE(now < (outage + 31'000'000)); // The interval between the retransmissions is limited.
        TEST_ASSERT_TRUE(cy_future_done(fut));
        TEST_ASSERT_EQUAL_INT(CY_OK, cy_future_error(fut));
        TEST_ASSERT_EQUAL_size_t(2U, delivered);
        TEST_ASSERT_EQUAL_UINT64(1U, cy_arrival_count(sub));

        e2e::cleanup_case(net, now, { fut }, { sub }, { pub }, step_us, 40'000, 20'000U);
    }
}

// The payload delivered via a unicast retransmission must not be truncated below the extent of the subscriber.
void unicast_retransmission_case(const std::uint64_t             seed,
                                 const char* const               sub_name,
                                 const std::vector<std::size_t>& sub_extents,
                                 const std::size_t               expected_size)
{
    constexpr std::size_t payload_size = 1000U;

    bool              drop_subject  = false;
    std::size_t       unicast_count = 0U;
    e2e::fault_plan_t faults{};
    e2e::fault_plan_add_drop(faults, [&](const e2e::frame_info_t& frame) {
        unicast_count += (is_rel_a_to_b(frame) && frame.unicast) ? 1U : 0U;
        return drop_subject && is_rel_a_to_b(frame) && !frame.unicast;
    });

    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK, e2e::sim_net_init(net, static_cast<std::uint32_t>(CY_SUBJECT_ID_MODULUS_16bit), seed));
    e2e::sim_net_faults_set(net, &faults);
    cy_us_t now = 0;

    cy_publisher_t* const     pub = make_publisher(net, "e2e/b13/topic");
    std::vector<cy_future_t*> subs{};
    for (const std::size_t extent : sub_extents) {
        subs.push_back(cy_subscribe(e2e::sim_net_cy(net, e2e::sim_node_b), cy_str(sub_name), extent));
        TEST_ASSERT_NOT_NULL(subs.back());
        e2e::drive_for(net, now, 200'000, step_us);
    }

    std::vector<unsigned char> payload(payload_size);
    for (std::size_t i = 0U; i < payload.size(); i++) {
        payload.at(i) = static_cast<unsigned char>(i * 7U);
    }

    // The first message establishes the association; the second one is delivered only via unicast.
    std::vector<cy_future_t*> futures{};
    for (const bool drop : { false, true }) {
        drop_subject = drop;
        e2e::set_now(net, now);
        const cy_bytes_t msg = { .size = payload.size(), .data = payload.data(), .next = nullptr };
        futures.push_back(cy_publish_reliable(pub, now + publish_deadline, msg));
        TEST_ASSERT_NOT_NULL(futures.back());
        TEST_ASSERT_TRUE(e2e::wait_all_futures(net, now, futures, future_wait_us, step_us));
        e2e::assert_future_error(futures, CY_OK);
        TEST_ASSERT_EQUAL(drop, unicast_count > 0U);
        for (cy_future_t* const sub : subs) {
            const cy_arrival_t arrival = cy_arrival_move(sub);
            TEST_ASSERT_NOT_NULL(arrival.message.content);
            std::vector<unsigned char> received(cy_message_size(arrival.message.content));
            TEST_ASSERT_EQUAL_size_t(expected_size, received.size());
            TEST_ASSERT_EQUAL_size_t(received.size(),
                                     cy_message_read(arrival.message.content, 0U, received.size(), received.data()));
            TEST_ASSERT_EQUAL_MEMORY(payload.data(), received.data(), received.size());
            cy_message_refcount_dec(arrival.message.content);
        }
    }

    e2e::cleanup_case(net, now, futures, subs, { pub }, step_us, 40'000, 20'000U);
}

void test_api_pubsub_e2e_b13_unicast_retransmission_is_not_truncated()
{
    unicast_retransmission_case(0xB131U, "e2e/b13/topic", { 1000U }, 1000U);
    unicast_retransmission_case(0xB132U, "e2e/b13/topic", { 10U, 1000U }, 1000U); // The reader extent is increased.
    unicast_retransmission_case(0xB133U, "e2e/>", { 1000U }, 1000U);
    unicast_retransmission_case(0xB134U, "e2e/b13/topic", { 700U }, 700U);
}

// Scout replies are sent via unicast, so the unicast extent must accommodate the longest topic name.
void test_api_pubsub_e2e_b14_scout_discovers_longest_topic_name()
{
    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK,
                          e2e::sim_net_init(net, static_cast<std::uint32_t>(CY_SUBJECT_ID_MODULUS_16bit), 0xB14U));
    cy_us_t now = 0;

    const std::string     name = "e2e/" + std::string(CY_TOPIC_NAME_MAX - 4U, 'x');
    cy_publisher_t* const pub  = make_publisher(net, ("/" + name).c_str());
    e2e::drive_for(net, now, 30'000'000, step_us); // Wait for the initial gossip burst to end.
    cy_t* const cy = e2e::sim_net_cy(net, e2e::sim_node_b);
    TEST_ASSERT_NULL(cy_topic_find_by_name(cy, cy_str(name.c_str())));

    e2e::sim_net_clear_captures(net);
    cy_future_t* const sub = cy_subscribe(cy, cy_str("/e2e/>"), 64U);
    TEST_ASSERT_NOT_NULL(sub);
    e2e::drive_for(net, now, 100'000, step_us);
    TEST_ASSERT_TRUE(std::ranges::any_of(e2e::sim_net_captures(net), [](const e2e::frame_capture_t& x) {
        return x.frame.unicast && (x.frame.source == e2e::sim_node_a);
    }));
    TEST_ASSERT_NOT_NULL(cy_topic_find_by_name(cy, cy_str(name.c_str())));

    e2e::cleanup_case(net, now, {}, { sub }, { pub }, step_us, 40'000, 20'000U);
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
    RUN_TEST(test_api_pubsub_e2e_b01_drop_first_data_frame_for_each_message);
    RUN_TEST(test_api_pubsub_e2e_b02_drop_every_nth_data_frame);
    RUN_TEST(test_api_pubsub_e2e_b03_mid_stream_burst_data_loss_window);
    RUN_TEST(test_api_pubsub_e2e_b04_drop_first_ack_for_each_message);
    RUN_TEST(test_api_pubsub_e2e_b05_drop_acks_for_first_k_retry_cycles_then_recover);
    RUN_TEST(test_api_pubsub_e2e_b06_mixed_data_and_ack_loss_pattern);
    RUN_TEST(test_api_pubsub_e2e_b07_one_way_partition_a_to_b_then_heal_before_deadlines);
    RUN_TEST(test_api_pubsub_e2e_b08_one_way_partition_b_to_a_ack_blackout_then_heal);
    RUN_TEST(test_api_pubsub_e2e_b09_full_partition_interval_then_heal_within_deadlines);
    RUN_TEST(test_api_pubsub_e2e_b10_partition_longer_than_deadline_expected_failures);
    RUN_TEST(test_api_pubsub_e2e_b11_late_ack_after_failure_does_not_resurrect_future);
    RUN_TEST(test_api_pubsub_e2e_b12_transient_ack_send_media_failures_on_receiver_side_modeled_as_ack_egress_loss);
    RUN_TEST(test_api_pubsub_e2e_b13_unicast_retransmission_is_not_truncated);
    RUN_TEST(test_api_pubsub_e2e_b14_scout_discovers_longest_topic_name);
    RUN_TEST(test_api_pubsub_e2e_b15_late_retransmission_is_refused);
    RUN_TEST(test_api_pubsub_e2e_b16_retransmission_interval_is_limited);
    RUN_TEST(test_api_pubsub_e2e_b19_single_attempt_is_not_aborted_early);
    RUN_TEST(test_api_pubsub_e2e_b17_no_duplicates_after_long_outage);
    return UNITY_END();
}
