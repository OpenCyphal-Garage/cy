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
#include <cstring>
#include <limits>
#include <ranges>
#include <vector>

namespace {

constexpr std::uint8_t header_msg_rel  = 1U;
constexpr std::uint8_t header_msg_ack  = 2U;
constexpr std::uint8_t header_rsp_be   = 4U;
constexpr std::uint8_t header_rsp_rel  = 5U;
constexpr std::uint8_t header_rsp_ack  = 6U;
constexpr std::uint8_t header_rsp_nack = 7U;
constexpr std::uint8_t header_gossip   = 8U;

constexpr std::size_t header_size      = 24U;
constexpr cy_us_t     step_us          = 5'000;
constexpr cy_us_t     ack_timeout_us   = 20'000;
constexpr cy_us_t     wait_timeout_us  = 800'000;
constexpr cy_us_t     response_extent  = 256;
constexpr cy_us_t     respond_deadline = 200'000;

struct request_wire_info_t final
{
    std::uint64_t tag{ 0U };
    std::uint64_t topic_hash{ 0U };
};

struct response_control_t final
{
    std::uint8_t  header_type{ 0U };
    std::uint8_t  tag{ 0U };
    std::uint64_t seqno{ 0U };
    std::uint64_t topic_hash{ 0U };
    std::uint64_t message_tag{ 0U };
};

struct server_context_t final
{
    std::size_t   request_count{ 0U };
    std::size_t   responses_per_request{ 1U };
    std::uint64_t response_seq{ 0U };
    std::uint32_t response_publisher_id{ 700U };
    cy_err_t      first_respond_error{ CY_OK };
    std::uint64_t first_message_tag{ 0U };
    std::uint64_t first_topic_hash{ 0U };
};

struct reliable_server_context_t final
{
    std::size_t               request_count{ 0U };
    std::size_t               responses_per_request{ 1U };
    std::uint64_t             response_seq{ 0U };
    std::uint32_t             response_publisher_id{ 750U };
    std::size_t               submit_failures{ 0U };
    std::vector<cy_future_t*> futures{};
};

struct deferred_reliable_server_context_t final
{
    bool            captured{ false };
    std::size_t     request_count{ 0U };
    cy_breadcrumb_t breadcrumb{};
    cy_us_t         request_timestamp{ 0 };
};

struct callback_capture_t final
{
    std::size_t total{ 0U };
    std::size_t pending{ 0U };
    std::size_t done_ok{ 0U };
    std::size_t done_error{ 0U };
    bool        last_done{ false };
    cy_err_t    last_error{ CY_OK };
};

struct future_event_capture_t final
{
    std::size_t total{ 0U };
    std::size_t pending{ 0U };
    std::size_t done{ 0U };

    bool saw_pending_media{ false };
    bool saw_pending_lag{ false };
    bool saw_done_delivery{ false };

    bool     last_done{ false };
    cy_err_t last_error{ CY_OK };
};

struct realloc_fail_state_t final
{
    cy_platform_vtable_t* vtable{ nullptr };
    void* (*original)(cy_platform_t*, void*, std::size_t){ nullptr };
    std::size_t skip_new_remaining{ 0U };
    std::size_t fail_new_remaining{ 0U };
    bool        installed{ false };
};

realloc_fail_state_t& realloc_fail_state()
{
    static realloc_fail_state_t state{}; // NOLINT(*-non-const-global-variables)
    return state;
}

extern "C" void* realloc_fail_wrapper(cy_platform_t* const platform, void* const ptr, const std::size_t size)
{
    realloc_fail_state_t& state = realloc_fail_state();
    if (state.installed && (ptr == nullptr) && (size > 0U)) {
        if (state.skip_new_remaining > 0U) {
            state.skip_new_remaining--;
        } else if (state.fail_new_remaining > 0U) {
            state.fail_new_remaining--;
            return nullptr;
        }
    }
    return state.original(platform, ptr, size);
}

void write_u40(unsigned char* const out, const std::uint64_t value)
{
    for (std::size_t i = 0U; i < 5U; i++) {
        out[i] = static_cast<unsigned char>((value >> (i * 8U)) & 0xFFU);
    }
}

void write_u64(unsigned char* const out, const std::uint64_t value)
{
    for (std::size_t i = 0U; i < 8U; i++) {
        out[i] = static_cast<unsigned char>((value >> (i * 8U)) & 0xFFU);
    }
}

std::uint64_t read_u40(const unsigned char* const in)
{
    std::uint64_t out = 0U;
    for (std::size_t i = 0U; i < 5U; i++) {
        out |= static_cast<std::uint64_t>(in[i]) << (i * 8U);
    }
    return out;
}

std::uint64_t read_u64(const unsigned char* const in)
{
    std::uint64_t out = 0U;
    for (std::size_t i = 0U; i < 8U; i++) {
        out |= static_cast<std::uint64_t>(in[i]) << (i * 8U);
    }
    return out;
}

void install_fail_new_alloc_after(e2e::sim_net_t& net,
                                  std::size_t     node_index,
                                  std::size_t     skip_count,
                                  std::size_t     fail_count);

void install_fail_next_new_alloc(e2e::sim_net_t& net, const std::size_t node_index, const std::size_t fail_count)
{
    install_fail_new_alloc_after(net, node_index, 0U, fail_count);
}

void install_fail_new_alloc_after(e2e::sim_net_t&   net,
                                  const std::size_t node_index,
                                  const std::size_t skip_count,
                                  const std::size_t fail_count)
{
    realloc_fail_state_t& state = realloc_fail_state();
    TEST_ASSERT_FALSE(state.installed);
    cy_platform_t* const platform = e2e::sim_net_platform(net, node_index);
    TEST_ASSERT_NOT_NULL(platform);
    TEST_ASSERT_NOT_NULL(platform->vtable);
    cy_platform_vtable_t* const vtbl = &net.nodes.at(node_index).vtable;
    state                            = realloc_fail_state_t{};
    state.vtable                     = vtbl;
    state.original                   = vtbl->realloc;
    state.skip_new_remaining         = skip_count;
    state.fail_new_remaining         = fail_count;
    state.installed                  = true;
    TEST_ASSERT_NOT_NULL(state.original);
    vtbl->realloc = realloc_fail_wrapper;
}

void restore_realloc_wrapper()
{
    realloc_fail_state_t& state = realloc_fail_state();
    if (state.installed) {
        TEST_ASSERT_NOT_NULL(state.vtable);
        state.vtable->realloc = state.original;
        state                 = realloc_fail_state_t{};
    }
}

bool wait_until_done(e2e::sim_net_t& net, cy_us_t& now, const cy_future_t* const future, const cy_us_t timeout)
{
    const cy_us_t end = now + timeout;
    while (now <= end) {
        if (cy_future_done(future)) {
            return true;
        }
        TEST_ASSERT_EQUAL_INT(CY_OK, e2e::drive_round(net, now, now));
        now += step_us;
    }
    return false;
}

void assert_request_state(const cy_future_t* const future, const bool done, const cy_err_t error)
{
    TEST_ASSERT_EQUAL_INT(done ? 1 : 0, cy_future_done(future) ? 1 : 0);
    TEST_ASSERT_EQUAL_INT(error, cy_future_error(future));
}

cy_publisher_t* make_client(e2e::sim_net_t& net, const char* const topic_name)
{
    cy_publisher_t* const out =
      cy_advertise_client(e2e::sim_net_cy(net, e2e::sim_node_a), cy_str(topic_name), response_extent);
    TEST_ASSERT_NOT_NULL(out);
    cy_ack_timeout_set(out, ack_timeout_us, 0);
    return out;
}

cy_future_t* make_server_subscriber(e2e::sim_net_t& net, const char* const topic_name, server_context_t& context);
cy_future_t* make_server_subscriber_reliable(e2e::sim_net_t&            net,
                                             const char* const          topic_name,
                                             reliable_server_context_t& context);
cy_future_t* make_server_subscriber_capture_only(e2e::sim_net_t&                     net,
                                                 const char* const                   topic_name,
                                                 deferred_reliable_server_context_t& context);

extern "C" void on_server_request(cy_future_t* const sub)
{
    const cy_arrival_t arrival = cy_arrival_move(sub);
    if (arrival.message.content == nullptr) {
        return;
    }

    auto* const ctx = static_cast<server_context_t*>(cy_future_context(sub).ptr[0]);
    TEST_ASSERT_NOT_NULL(ctx);
    ctx->request_count++;
    if (ctx->request_count == 1U) {
        ctx->first_message_tag = arrival.breadcrumb.message_tag;
        ctx->first_topic_hash  = arrival.breadcrumb.topic_hash;
    }

    cy_breadcrumb_t breadcrumb = arrival.breadcrumb;
    for (std::size_t i = 0U; i < ctx->responses_per_request; i++) {
        const auto       payload = e2e::app_payload_pack(ctx->response_publisher_id, ++ctx->response_seq);
        const cy_bytes_t msg     = { .size = payload.size(), .data = payload.data(), .next = nullptr };
        const cy_err_t   err     = cy_respond(&breadcrumb, arrival.message.timestamp + respond_deadline, msg);
        if ((ctx->first_respond_error == CY_OK) && (err != CY_OK)) {
            ctx->first_respond_error = err;
        }
    }
    cy_message_refcount_dec(arrival.message.content);
}

cy_future_t* make_server_subscriber(e2e::sim_net_t& net, const char* const topic_name, server_context_t& context)
{
    cy_future_t* const out = cy_subscribe(e2e::sim_net_cy(net, e2e::sim_node_b), cy_str(topic_name), 512U);
    TEST_ASSERT_NOT_NULL(out);
    cy_user_context_t ctx = CY_USER_CONTEXT_EMPTY;
    ctx.ptr[0]            = &context;
    cy_future_context_set(out, ctx);
    cy_future_callback_set(out, on_server_request);
    return out;
}

extern "C" void on_server_request_reliable(cy_future_t* const sub)
{
    const cy_arrival_t arrival = cy_arrival_move(sub);
    if (arrival.message.content == nullptr) {
        return;
    }

    auto* const ctx = static_cast<reliable_server_context_t*>(cy_future_context(sub).ptr[0]);
    TEST_ASSERT_NOT_NULL(ctx);
    ctx->request_count++;

    cy_breadcrumb_t breadcrumb = arrival.breadcrumb;
    for (std::size_t i = 0U; i < ctx->responses_per_request; i++) {
        const auto         payload = e2e::app_payload_pack(ctx->response_publisher_id, ++ctx->response_seq);
        const cy_bytes_t   msg     = { .size = payload.size(), .data = payload.data(), .next = nullptr };
        cy_future_t* const fut = cy_respond_reliable(&breadcrumb, arrival.message.timestamp + respond_deadline, msg);
        if (fut != nullptr) {
            ctx->futures.push_back(fut);
        } else {
            ctx->submit_failures++;
        }
    }
    cy_message_refcount_dec(arrival.message.content);
}

cy_future_t* make_server_subscriber_reliable(e2e::sim_net_t&            net,
                                             const char* const          topic_name,
                                             reliable_server_context_t& context)
{
    cy_future_t* const out = cy_subscribe(e2e::sim_net_cy(net, e2e::sim_node_b), cy_str(topic_name), 512U);
    TEST_ASSERT_NOT_NULL(out);
    cy_user_context_t ctx = CY_USER_CONTEXT_EMPTY;
    ctx.ptr[0]            = &context;
    cy_future_context_set(out, ctx);
    cy_future_callback_set(out, on_server_request_reliable);
    return out;
}

extern "C" void on_server_request_capture_only(cy_future_t* const sub)
{
    const cy_arrival_t arrival = cy_arrival_move(sub);
    if (arrival.message.content == nullptr) {
        return;
    }

    auto* const ctx = static_cast<deferred_reliable_server_context_t*>(cy_future_context(sub).ptr[0]);
    TEST_ASSERT_NOT_NULL(ctx);
    ctx->request_count++;
    if (!ctx->captured) {
        ctx->captured          = true;
        ctx->breadcrumb        = arrival.breadcrumb;
        ctx->request_timestamp = arrival.message.timestamp;
    }
    cy_message_refcount_dec(arrival.message.content);
}

cy_future_t* make_server_subscriber_capture_only(e2e::sim_net_t&                     net,
                                                 const char* const                   topic_name,
                                                 deferred_reliable_server_context_t& context)
{
    cy_future_t* const out = cy_subscribe(e2e::sim_net_cy(net, e2e::sim_node_b), cy_str(topic_name), 512U);
    TEST_ASSERT_NOT_NULL(out);
    cy_user_context_t ctx = CY_USER_CONTEXT_EMPTY;
    ctx.ptr[0]            = &context;
    cy_future_context_set(out, ctx);
    cy_future_callback_set(out, on_server_request_capture_only);
    return out;
}

cy_future_t* request_once(cy_publisher_t* const      client,
                          const cy_us_t              now,
                          const std::uint32_t        publisher_id,
                          const std::uint64_t        sequence,
                          const cy_us_t              delivery_deadline_offset,
                          const cy_us_t              response_timeout,
                          const cy_future_callback_t callback         = nullptr,
                          void* const                callback_context = nullptr)
{
    const auto         payload = e2e::app_payload_pack(publisher_id, sequence);
    const cy_bytes_t   msg     = { .size = payload.size(), .data = payload.data(), .next = nullptr };
    cy_future_t* const fut     = cy_request(client, now + delivery_deadline_offset, response_timeout, msg);
    if ((fut != nullptr) && (callback != nullptr)) {
        cy_user_context_t ctx = CY_USER_CONTEXT_EMPTY;
        ctx.ptr[0]            = callback_context;
        cy_future_context_set(fut, ctx);
        cy_future_callback_set(fut, callback);
    }
    return fut;
}

request_wire_info_t last_request_wire(const e2e::sim_net_t& net)
{
    request_wire_info_t out{};
    const auto&         captures = e2e::sim_net_captures(net);
    bool                found    = false;
    for (const e2e::frame_capture_t& cap : std::ranges::reverse_view(captures)) {
        if (cap.dropped) {
            continue;
        }
        if ((cap.frame.source == e2e::sim_node_a) && (cap.frame.destination == e2e::sim_node_b) && !cap.frame.unicast &&
            (cap.frame.header_type == header_msg_rel) && cap.frame.has_tag && cap.frame.has_topic_hash) {
            out.tag        = cap.frame.tag;
            out.topic_hash = cap.frame.topic_hash;
            found          = true;
            break;
        }
    }
    TEST_ASSERT_TRUE(found);
    return out;
}

void inject_response_wire(e2e::sim_net_t&                   net,
                          const std::uint8_t                type,
                          const std::uint8_t                tag,
                          const std::uint64_t               seqno,
                          const std::uint64_t               topic_hash,
                          const std::uint64_t               message_tag,
                          const std::vector<unsigned char>& payload,
                          const cy_us_t                     timestamp,
                          const bool                        as_multicast       = false,
                          const std::uint64_t               remote_id_override = 0U,
                          const std::uint8_t                reserved           = 0U)
{
    std::vector<unsigned char> wire(header_size + payload.size(), 0U);
    wire.at(0) = type;
    wire.at(1) = tag;
    write_u40(&wire.at(2), seqno);
    // The deadline is not known, so the log-timeout is the maximum.
    wire.at(7) = static_cast<unsigned char>(((type == header_rsp_rel) ? 0x0FU : 0U) | reserved);
    write_u64(&wire.at(8), topic_hash);
    write_u64(&wire.at(16), message_tag);
    if (!payload.empty()) {
        (void)std::ranges::copy(payload, wire.begin() + static_cast<std::ptrdiff_t>(header_size));
    }

    cy_message_t* const msg =
      cy_test_message_make(&e2e::sim_net_message_heap(net, e2e::sim_node_a), wire.data(), wire.size());
    TEST_ASSERT_NOT_NULL(msg);

    cy_lane_t lane{};
    lane.id   = (remote_id_override == 0U) ? e2e::sim_net_node_id(net, e2e::sim_node_b) : remote_id_override;
    lane.prio = cy_prio_nominal;
    std::memset(lane.ctx.state, 0, sizeof(lane.ctx.state));
    std::memcpy(lane.ctx.state, &lane.id, std::min(sizeof(lane.ctx.state), sizeof(lane.id)));

    cy_message_ts_t mts{};
    mts.timestamp = timestamp;
    mts.content   = msg;

    if (as_multicast) {
        cy_subject_reader_t fake_reader{};
        fake_reader.subject_id = 1U;
        cy_on_message(e2e::sim_net_platform(net, e2e::sim_node_a), lane, &fake_reader.subject_id, mts);
    } else {
        cy_on_message(e2e::sim_net_platform(net, e2e::sim_node_a), lane, nullptr, mts);
    }
}

std::vector<response_control_t> response_controls_since(const e2e::sim_net_t& net, const std::size_t start_index)
{
    std::vector<response_control_t> out{};
    const auto&                     captures = e2e::sim_net_captures(net);
    for (std::size_t i = start_index; i < captures.size(); i++) {
        const e2e::frame_capture_t& cap = captures.at(i);
        if (cap.dropped || !cap.frame.unicast || (cap.frame.source != e2e::sim_node_a) ||
            (cap.frame.destination != e2e::sim_node_b)) {
            continue;
        }
        if ((cap.frame.header_type != header_rsp_ack) && (cap.frame.header_type != header_rsp_nack)) {
            continue;
        }
        TEST_ASSERT_TRUE(cap.frame.wire.size() >= header_size);
        response_control_t item{};
        item.header_type = cap.frame.header_type;
        item.tag         = cap.frame.wire.at(1U);
        item.seqno       = read_u40(&cap.frame.wire.at(2U));
        item.topic_hash  = read_u64(&cap.frame.wire.at(8U));
        item.message_tag = read_u64(&cap.frame.wire.at(16U));
        out.push_back(item);
    }
    return out;
}

bool unpack_response_payload(const cy_response_t& response, e2e::app_payload_t& out)
{
    if (response.message.content == nullptr) {
        return false;
    }
    std::array<unsigned char, 32> bytes{};
    const std::size_t             size = cy_message_read(response.message.content, 0U, bytes.size(), bytes.data());
    return e2e::app_payload_unpack(bytes.data(), size, out);
}

template <typename Predicate>
bool wait_until(e2e::sim_net_t& net, cy_us_t& now, const cy_us_t timeout, Predicate predicate)
{
    const cy_us_t end = now + timeout;
    while (now <= end) {
        if (predicate()) {
            return true;
        }
        TEST_ASSERT_EQUAL_INT(CY_OK, e2e::drive_round(net, now, now));
        now += step_us;
    }
    return false;
}

void cleanup_case(e2e::sim_net_t&                     net,
                  cy_us_t&                            now,
                  const std::vector<cy_future_t*>&    futures,
                  const std::vector<cy_future_t*>&    subscribers,
                  const std::vector<cy_publisher_t*>& publishers)
{
    e2e::cleanup_case(net, now, futures, subscribers, publishers, step_us, 40'000, 30'000U);
}

extern "C" void on_request_future(cy_future_t* const future)
{
    auto* const cap = static_cast<callback_capture_t*>(cy_future_context(future).ptr[0]);
    TEST_ASSERT_NOT_NULL(cap);
    cap->total++;
    cap->last_done  = cy_future_done(future);
    cap->last_error = cy_future_error(future);
    if (!cap->last_done) {
        cap->pending++;
    } else if (cap->last_error == CY_OK) {
        cap->done_ok++;
    } else {
        cap->done_error++;
    }
}

extern "C" void on_future_event(cy_future_t* const future)
{
    auto* const cap = static_cast<future_event_capture_t*>(cy_future_context(future).ptr[0]);
    TEST_ASSERT_NOT_NULL(cap);
    cap->total++;
    cap->last_done  = cy_future_done(future);
    cap->last_error = cy_future_error(future);
    if (cap->last_done) {
        cap->done++;
        cap->saw_done_delivery = cap->saw_done_delivery || (cap->last_error == CY_ERR_DELIVERY);
    } else {
        cap->pending++;
        cap->saw_pending_media = cap->saw_pending_media || (cap->last_error == CY_ERR_MEDIA);
        cap->saw_pending_lag   = cap->saw_pending_lag || (cap->last_error == CY_ERR_LAG);
    }
}

void test_api_rpc_e2e_r01_argument_validation()
{
    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK, e2e::sim_net_init(net));
    cy_us_t now = 0;

    cy_publisher_t* const client = make_client(net, "rpc/r01/topic");
    const cy_bytes_t      empty  = { .size = 0U, .data = nullptr, .next = nullptr };
    const cy_bytes_t      bad    = { .size = 1U, .data = nullptr, .next = nullptr };

    TEST_ASSERT_NULL(cy_request(nullptr, now + 100'000, 50'000, empty));
    TEST_ASSERT_NULL(cy_request(client, -1, 50'000, empty));
    TEST_ASSERT_NULL(cy_request(client, now + 100'000, -1, empty));
    TEST_ASSERT_NULL(cy_request(client, now + 100'000, 50'000, bad));
    cy_future_t* const valid_empty = cy_request(client, now + 100'000, 50'000, empty);
    TEST_ASSERT_NOT_NULL(valid_empty);
    cy_future_destroy(valid_empty);

    const cy_response_t none_from_null = cy_response_move(nullptr);
    TEST_ASSERT_NULL(none_from_null.message.content);

    const auto         payload = e2e::app_payload_pack(42U, 1U);
    const cy_bytes_t   msg     = { .size = payload.size(), .data = payload.data(), .next = nullptr };
    cy_future_t* const pub_fut = cy_publish_reliable(client, now + 100'000, msg);
    TEST_ASSERT_NOT_NULL(pub_fut);
    const cy_response_t none_from_wrong_type = cy_response_move(pub_fut);
    TEST_ASSERT_NULL(none_from_wrong_type.message.content);
    cy_future_destroy(pub_fut);

    cleanup_case(net, now, {}, {}, { client });
}

void test_api_rpc_e2e_r02_single_response_success_and_move_semantics()
{
    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK, e2e::sim_net_init(net));
    cy_us_t now = 0;

    static constexpr const char* topic_name = "rpc/r02/topic";
    cy_publisher_t* const        client     = make_client(net, topic_name);
    server_context_t             server{};
    cy_future_t* const           server_sub = make_server_subscriber(net, topic_name, server);

    e2e::set_now(net, now);
    cy_future_t* const request = request_once(client, now, 1U, 1U, 200'000, 200'000);
    TEST_ASSERT_NOT_NULL(request);

    TEST_ASSERT_TRUE(wait_until_done(net, now, request, wait_timeout_us));
    assert_request_state(request, true, CY_OK);
    TEST_ASSERT_EQUAL_size_t(1U, server.request_count);
    TEST_ASSERT_EQUAL_UINT8(CY_OK, server.first_respond_error);

    const cy_response_t response = cy_response_move(request);
    TEST_ASSERT_NOT_NULL(response.message.content);
    TEST_ASSERT_EQUAL_UINT64(e2e::sim_net_node_id(net, e2e::sim_node_b), response.remote_id);
    TEST_ASSERT_EQUAL_UINT64(0U, response.seqno);
    e2e::app_payload_t payload{};
    TEST_ASSERT_TRUE(unpack_response_payload(response, payload));
    TEST_ASSERT_EQUAL_UINT32(server.response_publisher_id, payload.publisher_id);
    TEST_ASSERT_EQUAL_UINT64(1U, payload.sequence);
    cy_message_refcount_dec(response.message.content);

    TEST_ASSERT_FALSE(cy_future_done(request));
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_future_error(request));
    const cy_response_t none = cy_response_move(request);
    TEST_ASSERT_NULL(none.message.content);

    e2e::drive_for(net, now, 220'000, step_us);
    assert_request_state(request, true, CY_ERR_LIVENESS);

    cleanup_case(net, now, { request }, { server_sub }, { client });
}

void test_api_rpc_e2e_r03_stream_overwrite_latest_wins()
{
    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK, e2e::sim_net_init(net));
    cy_us_t now = 0;

    static constexpr const char* topic_name = "rpc/r03/topic";
    cy_publisher_t* const        client     = make_client(net, topic_name);
    server_context_t             server{};
    server.responses_per_request  = 3U;
    cy_future_t* const server_sub = make_server_subscriber(net, topic_name, server);

    e2e::set_now(net, now);
    cy_future_t* const request = request_once(client, now, 2U, 1U, 200'000, 200'000);
    TEST_ASSERT_NOT_NULL(request);

    TEST_ASSERT_TRUE(wait_until_done(net, now, request, wait_timeout_us));
    assert_request_state(request, true, CY_OK);
    TEST_ASSERT_EQUAL_size_t(1U, server.request_count);
    TEST_ASSERT_EQUAL_UINT64(3U, server.response_seq);

    const cy_response_t response = cy_response_move(request);
    TEST_ASSERT_NOT_NULL(response.message.content);
    TEST_ASSERT_EQUAL_UINT64(2U, response.seqno);
    e2e::app_payload_t payload{};
    TEST_ASSERT_TRUE(unpack_response_payload(response, payload));
    TEST_ASSERT_EQUAL_UINT64(3U, payload.sequence);
    cy_message_refcount_dec(response.message.content);

    cleanup_case(net, now, { request }, { server_sub }, { client });
}

void test_api_rpc_e2e_r04_failure_then_late_success_transition()
{
    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK, e2e::sim_net_init(net));
    cy_us_t now = 0;

    static constexpr const char* topic_name = "rpc/r04/topic";
    cy_publisher_t* const        client     = make_client(net, topic_name);
    server_context_t             server{};
    server.responses_per_request  = 0U;
    cy_future_t* const server_sub = make_server_subscriber(net, topic_name, server);

    e2e::set_now(net, now);
    cy_future_t* const request = request_once(client, now, 3U, 1U, 80'000, 40'000);
    TEST_ASSERT_NOT_NULL(request);

    const request_wire_info_t req_wire = last_request_wire(net);
    TEST_ASSERT_TRUE(wait_until_done(net, now, request, wait_timeout_us));
    assert_request_state(request, true, CY_ERR_LIVENESS);

    const auto payload = e2e::app_payload_pack(900U, 1U);
    inject_response_wire(net,
                         header_rsp_be,
                         0U,
                         0U,
                         req_wire.topic_hash,
                         req_wire.tag,
                         std::vector<unsigned char>(payload.begin(), payload.end()),
                         now + 1);
    assert_request_state(request, true, CY_OK);

    const cy_response_t response = cy_response_move(request);
    TEST_ASSERT_NOT_NULL(response.message.content);
    e2e::app_payload_t got{};
    TEST_ASSERT_TRUE(unpack_response_payload(response, got));
    TEST_ASSERT_EQUAL_UINT32(900U, got.publisher_id);
    TEST_ASSERT_EQUAL_UINT64(1U, got.sequence);
    cy_message_refcount_dec(response.message.content);

    cleanup_case(net, now, { request }, { server_sub }, { client });
}

void test_api_rpc_e2e_r05_reliable_response_ack_and_duplicate_ack()
{
    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK, e2e::sim_net_init(net));
    cy_us_t now = 0;

    static constexpr const char* topic_name = "rpc/r05/topic";
    cy_publisher_t* const        client     = make_client(net, topic_name);
    server_context_t             server{};
    server.responses_per_request  = 0U;
    cy_future_t* const server_sub = make_server_subscriber(net, topic_name, server);

    e2e::set_now(net, now);
    cy_future_t* const request = request_once(client, now, 4U, 1U, 220'000, 220'000);
    TEST_ASSERT_NOT_NULL(request);

    const request_wire_info_t req_wire = last_request_wire(net);
    const std::size_t         before   = e2e::sim_net_captures(net).size();

    const auto payload = e2e::app_payload_pack(901U, 1U);
    inject_response_wire(net,
                         header_rsp_rel,
                         0x42U,
                         0U,
                         req_wire.topic_hash,
                         req_wire.tag,
                         std::vector<unsigned char>(payload.begin(), payload.end()),
                         now + 1);
    assert_request_state(request, true, CY_OK);
    std::vector<response_control_t> controls = response_controls_since(net, before);
    TEST_ASSERT_EQUAL_size_t(1U, controls.size());
    TEST_ASSERT_EQUAL_UINT8(header_rsp_ack, controls.at(0).header_type);
    TEST_ASSERT_EQUAL_UINT8(0x42U, controls.at(0).tag);
    TEST_ASSERT_EQUAL_UINT64(0U, controls.at(0).seqno);
    TEST_ASSERT_EQUAL_UINT64(req_wire.topic_hash, controls.at(0).topic_hash);
    TEST_ASSERT_EQUAL_UINT64(req_wire.tag, controls.at(0).message_tag);

    const cy_response_t first = cy_response_move(request);
    TEST_ASSERT_NOT_NULL(first.message.content);
    cy_message_refcount_dec(first.message.content);
    TEST_ASSERT_FALSE(cy_future_done(request));
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_future_error(request));

    const std::size_t before_dup = e2e::sim_net_captures(net).size();
    inject_response_wire(net,
                         header_rsp_rel,
                         0x42U,
                         0U,
                         req_wire.topic_hash,
                         req_wire.tag,
                         std::vector<unsigned char>(payload.begin(), payload.end()),
                         now + 2);
    controls = response_controls_since(net, before_dup);
    TEST_ASSERT_EQUAL_size_t(1U, controls.size());
    TEST_ASSERT_EQUAL_UINT8(header_rsp_ack, controls.at(0).header_type);
    assert_request_state(request, false, CY_OK);
    const cy_response_t none = cy_response_move(request);
    TEST_ASSERT_NULL(none.message.content);

    cleanup_case(net, now, { request }, { server_sub }, { client });
}

void test_api_rpc_e2e_r06_old_response_is_ignored_and_unknown_is_nacked()
{
    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK, e2e::sim_net_init(net));
    cy_us_t now = 0;

    static constexpr const char* topic_name = "rpc/r06/topic";
    cy_publisher_t* const        client     = make_client(net, topic_name);
    server_context_t             server{};
    server.responses_per_request  = 0U;
    cy_future_t* const server_sub = make_server_subscriber(net, topic_name, server);

    e2e::set_now(net, now);
    cy_future_t* const request = request_once(client, now, 5U, 1U, 220'000, 220'000);
    TEST_ASSERT_NOT_NULL(request);
    const request_wire_info_t req_wire = last_request_wire(net);

    const auto        payload  = e2e::app_payload_pack(902U, 1U);
    const std::size_t before_a = e2e::sim_net_captures(net).size();
    inject_response_wire(net,
                         header_rsp_rel,
                         0x33U,
                         10'000U,
                         req_wire.topic_hash,
                         req_wire.tag,
                         std::vector<unsigned char>(payload.begin(), payload.end()),
                         now + 1);
    std::vector<response_control_t> controls = response_controls_since(net, before_a);
    TEST_ASSERT_EQUAL_size_t(1U, controls.size());
    TEST_ASSERT_EQUAL_UINT8(header_rsp_ack, controls.at(0).header_type);

    const cy_response_t first = cy_response_move(request);
    TEST_ASSERT_NOT_NULL(first.message.content);
    cy_message_refcount_dec(first.message.content);

    const std::size_t before_b = e2e::sim_net_captures(net).size();
    inject_response_wire(net,
                         header_rsp_rel,
                         0x34U,
                         0U,
                         req_wire.topic_hash,
                         req_wire.tag,
                         std::vector<unsigned char>(payload.begin(), payload.end()),
                         now + 2);
    controls = response_controls_since(net, before_b);
    TEST_ASSERT_EQUAL_size_t(0U, controls.size());
    TEST_ASSERT_EQUAL_UINT64(1U, cy_response_count(request)); // Not delivered either.

    const std::size_t before_c = e2e::sim_net_captures(net).size();
    inject_response_wire(net,
                         header_rsp_rel,
                         0x35U,
                         0U,
                         req_wire.topic_hash + 123U,
                         req_wire.tag + 100U,
                         std::vector<unsigned char>(payload.begin(), payload.end()),
                         now + 3);
    controls = response_controls_since(net, before_c);
    TEST_ASSERT_EQUAL_size_t(1U, controls.size());
    TEST_ASSERT_EQUAL_UINT8(header_rsp_nack, controls.at(0).header_type);

    // The same old response is NACKed once the request is gone.
    cy_future_destroy(request);
    const std::size_t before_d = e2e::sim_net_captures(net).size();
    inject_response_wire(net,
                         header_rsp_rel,
                         0x36U,
                         0U,
                         req_wire.topic_hash,
                         req_wire.tag,
                         std::vector<unsigned char>(payload.begin(), payload.end()),
                         now + 4);
    controls = response_controls_since(net, before_d);
    TEST_ASSERT_EQUAL_size_t(1U, controls.size());
    TEST_ASSERT_EQUAL_UINT8(header_rsp_nack, controls.at(0).header_type);

    cleanup_case(net, now, {}, { server_sub }, { client });
}

// The server must be able to tell a client that is gone from one that cannot accept a late retransmission.
// The first response arrives after so many newer ones that the client no longer remembers whether it was accepted.
void test_api_rpc_e2e_r31_late_response_does_not_end_the_stream()
{
    constexpr std::size_t   response_count  = 2'000U; // Must exceed the log of the client.
    constexpr cy_us_t       stream_deadline = 2'000'000;
    const e2e::fault_plan_t lost            = [] {
        e2e::fault_plan_t out{}; // The first transmission is lost; the retry arrives after all others.
        e2e::fault_plan_add_drop(out, [seen = false](const e2e::frame_info_t& f) mutable {
            const bool drop = !seen && (f.header_type == header_rsp_rel) && (read_u40(&f.wire.at(2U)) == 0U);
            seen            = seen || drop;
            return drop;
        });
        return out;
    }();
    const e2e::fault_plan_t delayed = [] {
        e2e::fault_plan_t out{}; // All newer responses overtake the first one in transit.
        e2e::fault_plan_add_delay(out, 50'000, [](const e2e::frame_info_t& f) {
            return (f.header_type == header_rsp_rel) && (read_u40(&f.wire.at(2U)) == 0U);
        });
        return out;
    }();
    for (const e2e::fault_plan_t* const faults : { &lost, &delayed }) {
        e2e::sim_net_t net{};
        TEST_ASSERT_EQUAL_INT(CY_OK, e2e::sim_net_init(net));
        e2e::sim_net_faults_set(net, faults);
        cy_us_t now = 0;

        static constexpr const char*       topic_name = "rpc/r31/topic";
        cy_publisher_t* const              client     = make_client(net, topic_name);
        deferred_reliable_server_context_t server{};
        cy_future_t* const                 server_sub = make_server_subscriber_capture_only(net, topic_name, server);

        e2e::set_now(net, now);
        cy_future_t* const request = request_once(client, now, 31U, 1U, 220'000, 10'000'000);
        TEST_ASSERT_NOT_NULL(request);
        TEST_ASSERT_TRUE(wait_until(net, now, wait_timeout_us, [&server]() { return server.captured; }));

        const auto       payload = e2e::app_payload_pack(931U, 1U);
        const cy_bytes_t msg     = { .size = payload.size(), .data = payload.data(), .next = nullptr };
        e2e::set_now(net, now);
        std::vector<cy_future_t*> futures{};
        for (std::size_t i = 0U; i < response_count; i++) {
            futures.push_back(cy_respond_reliable(&server.breadcrumb, now + stream_deadline, msg));
            TEST_ASSERT_NOT_NULL(futures.back());
        }

        TEST_ASSERT_TRUE(e2e::wait_all_futures(net, now, futures, stream_deadline * 2, step_us));
        TEST_ASSERT_EQUAL_INT(CY_ERR_DELIVERY, cy_future_error(futures.at(0)));
        for (std::size_t i = 1U; i < response_count; i++) {
            TEST_ASSERT_EQUAL_INT(CY_OK, cy_future_error(futures.at(i)));
        }
        TEST_ASSERT_EQUAL_UINT64(response_count - 1U, cy_response_count(request));

        // The stream goes on until the client actually leaves.
        futures.push_back(cy_respond_reliable(&server.breadcrumb, now + respond_deadline, msg));
        TEST_ASSERT_TRUE(wait_until_done(net, now, futures.back(), wait_timeout_us));
        TEST_ASSERT_EQUAL_INT(CY_OK, cy_future_error(futures.back()));
        cy_future_destroy(request);
        futures.push_back(cy_respond_reliable(&server.breadcrumb, now + respond_deadline, msg));
        TEST_ASSERT_TRUE(wait_until_done(net, now, futures.back(), wait_timeout_us));
        TEST_ASSERT_EQUAL_INT(CY_ERR_NACK, cy_future_error(futures.back()));

        cleanup_case(net, now, futures, { server_sub }, { client });
    }
}

// The interval between the attempts grows up to a limit, and the attempts continue until the deadline.
void check_response_retransmission_interval_limit(const cy_us_t baseline,
                                                  const cy_us_t max_interval,
                                                  const bool    is_default)
{
    const cy_us_t step           = baseline * 16; // The ACK timeout at the nominal priority.
    std::size_t   ramp_intervals = 0U;
    cy_us_t       ramp_duration  = 0;
    for (cy_us_t interval = step; interval < max_interval; interval *= 2) {
        ramp_intervals++;
        ramp_duration += interval;
    }
    // The second deadline leaves exactly enough time for the last attempt, the first one is short of it.
    for (const cy_us_t deadline : { ramp_duration + (max_interval * 4) - 1, ramp_duration + (max_interval * 4) }) {
        std::vector<cy_us_t> attempts{};
        std::vector<cy_us_t> tx_deadlines{};
        e2e::fault_plan_t    faults{};
        e2e::fault_plan_add_drop(faults, [&](const e2e::frame_info_t& f) {
            if (f.header_type == header_rsp_rel) {
                attempts.push_back(f.send_time);
                tx_deadlines.push_back(f.deadline);
            }
            return f.header_type == header_rsp_rel;
        });

        e2e::sim_net_t net{};
        TEST_ASSERT_EQUAL_INT(CY_OK, e2e::sim_net_init(net));
        e2e::sim_net_faults_set(net, &faults);
        cy_us_t now = 0;

        static constexpr const char*       topic_name = "rpc/r32/topic";
        cy_publisher_t* const              client     = make_client(net, topic_name);
        deferred_reliable_server_context_t server{};
        cy_future_t* const                 server_sub = make_server_subscriber_capture_only(net, topic_name, server);

        e2e::set_now(net, now);
        cy_future_t* const request = request_once(client, now, 32U, 1U, 220'000, 220'000);
        TEST_ASSERT_NOT_NULL(request);
        TEST_ASSERT_TRUE(wait_until(net, now, wait_timeout_us, [&server]() { return server.captured; }));

        if (!is_default) {
            cy_ack_timeout_default_set(e2e::sim_net_cy(net, e2e::sim_node_b), baseline, max_interval);
        }
        const auto       payload = e2e::app_payload_pack(932U, 1U);
        const cy_bytes_t msg     = { .size = payload.size(), .data = payload.data(), .next = nullptr };
        const cy_us_t    start   = now;
        e2e::set_now(net, now);
        cy_future_t* const fut = cy_respond_reliable(&server.breadcrumb, start + deadline, msg);
        TEST_ASSERT_NOT_NULL(fut);
        cy_ack_timeout_default_set(e2e::sim_net_cy(net, e2e::sim_node_b), 1, INT64_MAX); // No effect on pending ones.
        const auto advance_to = [&](const cy_us_t t) {
            now = t;
            TEST_ASSERT_EQUAL_INT(CY_OK, e2e::drive_round(net, now, now));
            e2e::sim_net_clear_captures(net);
        };
        cy_us_t expected = start;
        cy_us_t interval = step;
        while (true) {
            TEST_ASSERT_FALSE(cy_future_done(fut));
            TEST_ASSERT_EQUAL_INT(CY_OK, cy_future_error(fut)); // In particular, no false scheduler lag errors.
            TEST_ASSERT_EQUAL_INT64(expected, attempts.back());
            const std::size_t count = attempts.size();
            if ((start + deadline - (expected + interval)) < std::min(interval * 2, max_interval)) {
                break; // This was the last attempt.
            }
            expected += interval;
            interval = std::min(interval * 2, max_interval);
            advance_to(expected - 1);
            TEST_ASSERT_EQUAL_size_t(count, attempts.size());
            advance_to(expected);
            TEST_ASSERT_EQUAL_size_t(count + 1U, attempts.size());
            TEST_ASSERT_EQUAL_INT64(expected, tx_deadlines.at(count - 1U)); // Aborted when the next one is due.
        }
        TEST_ASSERT_EQUAL_INT64(start + deadline, tx_deadlines.back()); // The last one can take all remaining time.
        const std::size_t full_intervals = (deadline == (ramp_duration + (max_interval * 4))) ? 3U : 2U;
        TEST_ASSERT_EQUAL_size_t(1U + ramp_intervals + full_intervals, attempts.size());
        advance_to(start + deadline - 1);
        TEST_ASSERT_FALSE(cy_future_done(fut));
        advance_to(start + deadline);
        TEST_ASSERT_TRUE(cy_future_done(fut));
        TEST_ASSERT_EQUAL_INT(CY_ERR_DELIVERY, cy_future_error(fut));
        TEST_ASSERT_EQUAL_size_t(1U + ramp_intervals + full_intervals, attempts.size());

        cleanup_case(net, now, { request, fut }, { server_sub }, { client });
    }
}

void test_api_rpc_e2e_r32_response_retransmission_interval_is_limited()
{
    check_response_retransmission_interval_limit(16'000, 30'000'000, true);
    check_response_retransmission_interval_limit(10'000, 100'000'000, false);
    check_response_retransmission_interval_limit(100'000, 5'000'000, false);
}

// If there is no time for another attempt, the first one can take all of the time.
void test_api_rpc_e2e_r35_single_response_attempt_is_not_aborted_early()
{
    constexpr cy_us_t ack_timeout = 256'000; // At the nominal priority.
    for (const cy_us_t deadline : { ack_timeout / 2, ack_timeout * 2, (ack_timeout * 3) - 1 }) {
        std::vector<cy_us_t> tx_deadlines{};
        e2e::fault_plan_t    faults{};
        e2e::fault_plan_add_drop(faults, [&](const e2e::frame_info_t& f) {
            if (f.header_type == header_rsp_rel) {
                tx_deadlines.push_back(f.deadline);
            }
            return false;
        });
        e2e::sim_net_t net{};
        TEST_ASSERT_EQUAL_INT(CY_OK, e2e::sim_net_init(net));
        e2e::sim_net_faults_set(net, &faults);
        cy_us_t now = 0;

        static constexpr const char*       topic_name = "rpc/r35/topic";
        cy_publisher_t* const              client     = make_client(net, topic_name);
        deferred_reliable_server_context_t server{};
        cy_future_t* const                 server_sub = make_server_subscriber_capture_only(net, topic_name, server);

        e2e::set_now(net, now);
        cy_future_t* const request = request_once(client, now, 35U, 1U, 220'000, 220'000);
        TEST_ASSERT_NOT_NULL(request);
        TEST_ASSERT_TRUE(wait_until(net, now, wait_timeout_us, [&server]() { return server.captured; }));

        const auto       payload = e2e::app_payload_pack(935U, 1U);
        const cy_bytes_t msg     = { .size = payload.size(), .data = payload.data(), .next = nullptr };
        e2e::set_now(net, now);
        cy_future_t* const fut = cy_respond_reliable(&server.breadcrumb, now + deadline, msg);
        TEST_ASSERT_NOT_NULL(fut);
        TEST_ASSERT_EQUAL_size_t(1U, tx_deadlines.size());
        TEST_ASSERT_EQUAL_INT64(now + deadline, tx_deadlines.front());

        cleanup_case(net, now, { request, fut }, { server_sub }, { client });
    }
}

// The timestamp is that of the first frame, so it may be far in the past if the response is long and the link is slow.
void test_api_rpc_e2e_r33_slow_response_is_acked_in_time()
{
    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK, e2e::sim_net_init(net));
    cy_us_t now = 0;

    static constexpr const char* topic_name = "rpc/r33/topic";
    cy_publisher_t* const        client     = make_client(net, topic_name);
    server_context_t             server{};
    server.responses_per_request  = 0U;
    cy_future_t* const server_sub = make_server_subscriber(net, topic_name, server);

    e2e::set_now(net, now);
    cy_future_t* const request = request_once(client, now, 33U, 1U, 220'000, 100'000'000);
    TEST_ASSERT_NOT_NULL(request);
    const request_wire_info_t req_wire = last_request_wire(net);

    const auto    payload    = e2e::app_payload_pack(933U, 1U);
    const cy_us_t first_seen = now + 1;
    now += 20'000'000;
    e2e::set_now(net, now);
    for (const std::uint8_t expected : { header_rsp_ack, header_rsp_nack }) { // The second one is not known.
        const std::size_t before = e2e::sim_net_captures(net).size();
        inject_response_wire(net,
                             header_rsp_rel,
                             0x44U,
                             0U,
                             req_wire.topic_hash,
                             req_wire.tag + ((expected == header_rsp_ack) ? 0U : 100U),
                             std::vector<unsigned char>(payload.begin(), payload.end()),
                             first_seen);
        const std::vector<response_control_t> controls = response_controls_since(net, before);
        TEST_ASSERT_EQUAL_size_t(1U, controls.size());
        TEST_ASSERT_EQUAL_UINT8(expected, controls.at(0).header_type);
        const e2e::op_info_t& op = e2e::sim_net_op_fault_captures(net).back().op;
        TEST_ASSERT_TRUE(op.kind == e2e::op_kind_t::unicast_send);
        TEST_ASSERT_EQUAL_INT64(now + 30'000'000, op.deadline);
    }
    TEST_ASSERT_EQUAL_UINT64(1U, cy_response_count(request));

    cleanup_case(net, now, { request }, { server_sub }, { client });
}

// Likewise, the liveness timeout is counted from the end of the last response, not from its first frame.
void test_api_rpc_e2e_r34_slow_response_does_not_trip_liveness()
{
    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK, e2e::sim_net_init(net));
    cy_us_t now = 0;

    static constexpr const char* topic_name = "rpc/r34/topic";
    cy_publisher_t* const        client     = make_client(net, topic_name);
    server_context_t             server{};
    server.responses_per_request  = 0U;
    cy_future_t* const server_sub = make_server_subscriber(net, topic_name, server);
    cy_t* const        client_cy  = e2e::sim_net_cy(net, e2e::sim_node_a);

    e2e::set_now(net, now);
    cy_future_t* const request = request_once(client, now, 34U, 1U, 1'000'000, 5'000'000);
    TEST_ASSERT_NOT_NULL(request);
    const request_wire_info_t req_wire = last_request_wire(net);
    e2e::drive_for(net, now, 20'000, 1'000); // Let the request be acknowledged.

    const auto payload = e2e::app_payload_pack(934U, 1U);
    for (const std::uint8_t type : { header_rsp_be, header_rsp_rel }) { // Each takes longer than the timeout.
        const cy_us_t first_frame_at = now + 1;
        now += 5'500'000;
        e2e::set_now(net, now);
        inject_response_wire(net,
                             type,
                             0x45U,
                             (type == header_rsp_rel) ? 1U : 0U,
                             req_wire.topic_hash,
                             req_wire.tag,
                             std::vector<unsigned char>(payload.begin(), payload.end()),
                             first_frame_at);
        now += 4'999'999;
        e2e::set_now(net, now);
        TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_once(client_cy));
        assert_request_state(request, true, CY_OK);
        now += 2;
        e2e::set_now(net, now);
        TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_once(client_cy));
        TEST_ASSERT_EQUAL_INT(CY_ERR_LIVENESS, cy_future_error(request));
    }
    TEST_ASSERT_EQUAL_UINT64(2U, cy_response_count(request));

    cleanup_case(net, now, { request }, { server_sub }, { client });
}

// r07/r14 both open with seqno 5, so neither reaches the single-responder/seqno-0 shape that a client sees in
// practice. This is the black-box counterpart: after the future is destroyed, the retained state must still ACK
// the exact response it accepted, and NACK a different seqno or a different responder.
void test_api_rpc_e2e_r29_retained_solo_ack_and_nack()
{
    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK, e2e::sim_net_init(net));
    cy_us_t now = 0;

    static constexpr const char* topic_name = "rpc/r29/topic";
    cy_publisher_t* const        client     = make_client(net, topic_name);
    server_context_t             server{};
    server.responses_per_request  = 0U;
    cy_future_t* const server_sub = make_server_subscriber(net, topic_name, server);

    e2e::set_now(net, now);
    cy_future_t* const request = request_once(client, now, 6U, 1U, 220'000, 220'000);
    TEST_ASSERT_NOT_NULL(request);
    const request_wire_info_t        req_wire = last_request_wire(net);
    const auto                       payload  = e2e::app_payload_pack(929U, 1U);
    const std::vector<unsigned char> body(payload.begin(), payload.end());

    // First reliable response carries seqno 0 -- the inlined single-responder shape.
    inject_response_wire(net, header_rsp_rel, 0x60U, 0U, req_wire.topic_hash, req_wire.tag, body, now + 1);
    const cy_response_t first = cy_response_move(request);
    TEST_ASSERT_NOT_NULL(first.message.content);
    cy_message_refcount_dec(first.message.content);

    cy_future_destroy(request);

    // Same responder, same seqno -> ACK: destroying the future must not retract an accepted response.
    std::size_t before = e2e::sim_net_captures(net).size();
    inject_response_wire(net, header_rsp_rel, 0x60U, 0U, req_wire.topic_hash, req_wire.tag, body, now + 2);
    std::vector<response_control_t> controls = response_controls_since(net, before);
    TEST_ASSERT_EQUAL_size_t(1U, controls.size());
    TEST_ASSERT_EQUAL_UINT8(header_rsp_ack, controls.at(0).header_type);

    // Same responder, seqno 1 -> NACK: never seen, so never acked.
    before = e2e::sim_net_captures(net).size();
    inject_response_wire(net, header_rsp_rel, 0x61U, 1U, req_wire.topic_hash, req_wire.tag, body, now + 3);
    controls = response_controls_since(net, before);
    TEST_ASSERT_EQUAL_size_t(1U, controls.size());
    TEST_ASSERT_EQUAL_UINT8(header_rsp_nack, controls.at(0).header_type);

    // The unknown-responder case is r14's; it cannot be asserted here because the control frame for a forged
    // lane is addressed back to that lane, which response_controls_since() filters out.

    cleanup_case(net, now, {}, { server_sub }, { client });
}

// The client is gone right after accepting the response, and the ack is lost. The retransmission must be acked still.
// The client hears no gossips because gossip suppression may leave a long-lived publisher without any.
void test_api_rpc_e2e_r30_retained_ack_outlives_long_lived_client()
{
    std::size_t       acks_sent = 0U;
    e2e::fault_plan_t frame_faults{};
    e2e::fault_plan_add_drop(
      frame_faults,
      e2e::fault_predicate_all_of({ e2e::fault_predicate_direction(e2e::sim_node_b, e2e::sim_node_a),
                                    e2e::fault_predicate_header_type(header_gossip) }));
    e2e::fault_plan_add_drop(frame_faults, [&acks_sent](const e2e::frame_info_t& frame) {
        return (frame.header_type == header_rsp_ack) && (acks_sent++ == 0U); // Drop the first one.
    });

    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK, e2e::sim_net_init(net));
    e2e::sim_net_faults_set(net, &frame_faults);
    cy_us_t now = 0;

    static constexpr const char* topic_name = "rpc/r30/topic";
    cy_publisher_t* const        client     = make_client(net, topic_name);
    cy_priority_set(client, cy_prio_exceptional); // Ensure retry window fits inside respond deadline.
    reliable_server_context_t server{};
    cy_future_t* const        server_sub = make_server_subscriber_reliable(net, topic_name, server);
    e2e::drive_for(net, now, 100'000, step_us);
    now = 700'000'000; // Exceeds the implicit topic timeout.
    e2e::drive_for(net, now, 100'000, step_us);

    e2e::set_now(net, now);
    const std::size_t  before  = e2e::sim_net_captures(net).size();
    cy_future_t* const request = request_once(client, now, 30U, 1U, 220'000, 220'000);
    TEST_ASSERT_NOT_NULL(request);
    TEST_ASSERT_TRUE(wait_until(net, now, wait_timeout_us, [request]() { return cy_response_count(request) > 0U; }));
    TEST_ASSERT_EQUAL_size_t(1U, acks_sent);
    TEST_ASSERT_TRUE(response_controls_since(net, before).empty());
    TEST_ASSERT_EQUAL_size_t(1U, server.futures.size());
    TEST_ASSERT_FALSE(cy_future_done(server.futures.front()));
    cy_future_destroy(request);
    cy_unadvertise(client);

    TEST_ASSERT_TRUE(wait_until_done(net, now, server.futures.front(), wait_timeout_us));
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_future_error(server.futures.front()));
    const std::vector<response_control_t> controls = response_controls_since(net, before);
    TEST_ASSERT_EQUAL_size_t(1U, controls.size());
    TEST_ASSERT_EQUAL_UINT8(header_rsp_ack, controls.at(0).header_type);
    TEST_ASSERT_EQUAL_size_t(2U, acks_sent);

    e2e::sim_net_faults_set(net, nullptr);
    cleanup_case(net, now, { server.futures.front() }, { server_sub }, {});
}

void test_api_rpc_e2e_r07_retained_ack_seen_nack_unseen()
{
    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK, e2e::sim_net_init(net));
    cy_us_t now = 0;

    static constexpr const char* topic_name = "rpc/r07/topic";
    cy_publisher_t* const        client     = make_client(net, topic_name);
    server_context_t             server{};
    server.responses_per_request  = 0U;
    cy_future_t* const server_sub = make_server_subscriber(net, topic_name, server);

    e2e::set_now(net, now);
    cy_future_t* const request = request_once(client, now, 6U, 1U, 220'000, 220'000);
    TEST_ASSERT_NOT_NULL(request);
    const request_wire_info_t req_wire = last_request_wire(net);

    const auto payload = e2e::app_payload_pack(903U, 1U);
    inject_response_wire(net,
                         header_rsp_rel,
                         0x55U,
                         5U,
                         req_wire.topic_hash,
                         req_wire.tag,
                         std::vector<unsigned char>(payload.begin(), payload.end()),
                         now + 1);
    const cy_response_t first = cy_response_move(request);
    TEST_ASSERT_NOT_NULL(first.message.content);
    cy_message_refcount_dec(first.message.content);

    cy_future_destroy(request);

    const std::size_t before_dup = e2e::sim_net_captures(net).size();
    inject_response_wire(net,
                         header_rsp_rel,
                         0x55U,
                         5U,
                         req_wire.topic_hash,
                         req_wire.tag,
                         std::vector<unsigned char>(payload.begin(), payload.end()),
                         now + 2);
    std::vector<response_control_t> controls = response_controls_since(net, before_dup);
    TEST_ASSERT_EQUAL_size_t(1U, controls.size());
    TEST_ASSERT_EQUAL_UINT8(header_rsp_ack, controls.at(0).header_type);

    const std::size_t before_new = e2e::sim_net_captures(net).size();
    inject_response_wire(net,
                         header_rsp_rel,
                         0x56U,
                         6U,
                         req_wire.topic_hash,
                         req_wire.tag,
                         std::vector<unsigned char>(payload.begin(), payload.end()),
                         now + 3);
    controls = response_controls_since(net, before_new);
    TEST_ASSERT_EQUAL_size_t(1U, controls.size());
    TEST_ASSERT_EQUAL_UINT8(header_rsp_nack, controls.at(0).header_type);

    cleanup_case(net, now, {}, { server_sub }, { client });
}

void test_api_rpc_e2e_r08_multicast_response_is_rejected()
{
    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK, e2e::sim_net_init(net));
    cy_us_t now = 0;

    static constexpr const char* topic_name = "rpc/r08/topic";
    cy_publisher_t* const        client     = make_client(net, topic_name);
    server_context_t             server{};
    server.responses_per_request  = 0U;
    cy_future_t* const server_sub = make_server_subscriber(net, topic_name, server);
    cy_future_t* const sink_sub   = cy_subscribe(e2e::sim_net_cy(net, e2e::sim_node_a), cy_str("rpc/r08/sink"), 64U);
    TEST_ASSERT_NOT_NULL(sink_sub);

    e2e::set_now(net, now);
    cy_future_t* const request = request_once(client, now, 7U, 1U, 220'000, 220'000);
    TEST_ASSERT_NOT_NULL(request);
    const request_wire_info_t req_wire = last_request_wire(net);

    const auto        payload = e2e::app_payload_pack(904U, 1U);
    const std::size_t before  = e2e::sim_net_captures(net).size();
    inject_response_wire(net,
                         header_rsp_rel,
                         0x21U,
                         0U,
                         req_wire.topic_hash,
                         req_wire.tag,
                         std::vector<unsigned char>(payload.begin(), payload.end()),
                         now + 1,
                         true);
    const std::vector<response_control_t> controls = response_controls_since(net, before);
    TEST_ASSERT_TRUE(controls.empty());
    assert_request_state(request, false, CY_OK);

    const std::size_t before_msg_ack = e2e::sim_net_captures(net).size();
    inject_response_wire(net, header_msg_ack, 0U, 0U, req_wire.topic_hash, req_wire.tag, {}, now + 2, true);
    const std::vector<response_control_t> controls_msg_ack = response_controls_since(net, before_msg_ack);
    TEST_ASSERT_TRUE(controls_msg_ack.empty());
    assert_request_state(request, false, CY_OK);

    cleanup_case(net, now, { request }, { sink_sub, server_sub }, { client });
}

void test_api_rpc_e2e_r09_request_callback_status_transitions()
{
    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK, e2e::sim_net_init(net));
    cy_us_t now = 0;

    static constexpr const char* topic_name = "rpc/r09/topic";
    cy_publisher_t* const        client     = make_client(net, topic_name);
    server_context_t             server{};
    server.responses_per_request  = 0U;
    cy_future_t* const server_sub = make_server_subscriber(net, topic_name, server);
    callback_capture_t cb{};

    e2e::set_now(net, now);
    cy_future_t* const request = request_once(client, now, 8U, 1U, 80'000, 40'000, on_request_future, &cb);
    TEST_ASSERT_NOT_NULL(request);
    const request_wire_info_t req_wire = last_request_wire(net);

    TEST_ASSERT_TRUE(wait_until_done(net, now, request, wait_timeout_us));
    assert_request_state(request, true, CY_ERR_LIVENESS);
    TEST_ASSERT_TRUE(cb.done_error >= 1U);

    const auto payload = e2e::app_payload_pack(905U, 1U);
    inject_response_wire(net,
                         header_rsp_be,
                         0U,
                         0U,
                         req_wire.topic_hash,
                         req_wire.tag,
                         std::vector<unsigned char>(payload.begin(), payload.end()),
                         now + 1);
    assert_request_state(request, true, CY_OK);
    TEST_ASSERT_TRUE(cb.done_ok >= 1U);

    const cy_response_t response = cy_response_move(request);
    TEST_ASSERT_NOT_NULL(response.message.content);
    cy_message_refcount_dec(response.message.content);
    assert_request_state(request, false, CY_OK);

    e2e::drive_for(net, now, 80'000, step_us);
    assert_request_state(request, true, CY_ERR_LIVENESS);
    TEST_ASSERT_TRUE(cb.done_error >= 2U);
    TEST_ASSERT_TRUE(cb.total >= 3U);

    cleanup_case(net, now, { request }, { server_sub }, { client });
}

void test_api_rpc_e2e_r10_initial_publish_failure_returns_null()
{
    e2e::op_fault_plan_t op_faults{};
    e2e::op_fault_plan_add_fail(op_faults, CY_ERR_MEDIA, e2e::op_fault_predicate_all());

    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK, e2e::sim_net_init(net));
    e2e::sim_net_op_faults_set(net, &op_faults);
    cy_us_t now = 0;

    cy_publisher_t* const client = make_client(net, "rpc/r10/topic");
    e2e::set_now(net, now);
    TEST_ASSERT_NULL(request_once(client, now, 9U, 1U, 80'000, 40'000));

    e2e::sim_net_op_faults_set(net, nullptr);
    cleanup_case(net, now, {}, {}, { client });
}

void test_api_rpc_e2e_r11_request_publish_fails_without_response()
{
    e2e::fault_plan_t frame_faults{};
    e2e::fault_plan_add_drop(
      frame_faults,
      e2e::fault_predicate_all_of({ e2e::fault_predicate_direction(e2e::sim_node_a, e2e::sim_node_b),
                                    e2e::fault_predicate_header_type(header_msg_rel) }));

    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK, e2e::sim_net_init(net));
    e2e::sim_net_faults_set(net, &frame_faults);
    cy_us_t now = 0;

    cy_publisher_t* const client = make_client(net, "rpc/r11/topic");
    e2e::set_now(net, now);
    cy_future_t* const request = request_once(client, now, 10U, 1U, 80'000, 60'000);
    TEST_ASSERT_NOT_NULL(request);

    TEST_ASSERT_TRUE(wait_until_done(net, now, request, wait_timeout_us));
    TEST_ASSERT_TRUE(cy_future_done(request));
    TEST_ASSERT_EQUAL_INT(CY_ERR_DELIVERY, cy_future_error(request));

    cleanup_case(net, now, { request }, {}, { client });
}

void test_api_rpc_e2e_r12_concurrent_requests_are_correlated()
{
    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK, e2e::sim_net_init(net));
    cy_us_t now = 0;

    static constexpr const char* topic_name = "rpc/r12/topic";
    cy_publisher_t* const        client     = make_client(net, topic_name);
    server_context_t             server{};
    cy_future_t* const           server_sub = make_server_subscriber(net, topic_name, server);

    e2e::set_now(net, now);
    cy_future_t* const req_a = request_once(client, now, 11U, 1U, 250'000, 200'000);
    cy_future_t* const req_b = request_once(client, now, 11U, 2U, 250'000, 200'000);
    TEST_ASSERT_NOT_NULL(req_a);
    TEST_ASSERT_NOT_NULL(req_b);

    TEST_ASSERT_TRUE(wait_until_done(net, now, req_a, wait_timeout_us));
    TEST_ASSERT_TRUE(wait_until_done(net, now, req_b, wait_timeout_us));
    assert_request_state(req_a, true, CY_OK);
    assert_request_state(req_b, true, CY_OK);
    TEST_ASSERT_EQUAL_size_t(2U, server.request_count);

    const cy_response_t a = cy_response_move(req_a);
    const cy_response_t b = cy_response_move(req_b);
    TEST_ASSERT_NOT_NULL(a.message.content);
    TEST_ASSERT_NOT_NULL(b.message.content);
    e2e::app_payload_t pa{};
    e2e::app_payload_t pb{};
    TEST_ASSERT_TRUE(unpack_response_payload(a, pa));
    TEST_ASSERT_TRUE(unpack_response_payload(b, pb));
    cy_message_refcount_dec(a.message.content);
    cy_message_refcount_dec(b.message.content);
    TEST_ASSERT_TRUE(pa.sequence != pb.sequence);

    cleanup_case(net, now, { req_a, req_b }, { server_sub }, { client });
}

void test_api_rpc_e2e_r13_reliable_response_unknown_request_tag_nack()
{
    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK, e2e::sim_net_init(net));
    cy_us_t now = 0;

    static constexpr const char* topic_name = "rpc/r13/topic";
    cy_publisher_t* const        client     = make_client(net, topic_name);
    server_context_t             server{};
    server.responses_per_request  = 0U;
    cy_future_t* const server_sub = make_server_subscriber(net, topic_name, server);

    e2e::set_now(net, now);
    cy_future_t* const request = request_once(client, now, 12U, 1U, 220'000, 220'000);
    TEST_ASSERT_NOT_NULL(request);
    const request_wire_info_t req_wire = last_request_wire(net);

    const auto        payload = e2e::app_payload_pack(910U, 1U);
    const std::size_t before  = e2e::sim_net_captures(net).size();
    inject_response_wire(net,
                         header_rsp_rel,
                         0x61U,
                         0U,
                         req_wire.topic_hash,
                         req_wire.tag + 1U,
                         std::vector<unsigned char>(payload.begin(), payload.end()),
                         now + 1);

    const std::vector<response_control_t> controls = response_controls_since(net, before);
    TEST_ASSERT_EQUAL_size_t(1U, controls.size());
    TEST_ASSERT_EQUAL_UINT8(header_rsp_nack, controls.at(0).header_type);
    TEST_ASSERT_EQUAL_UINT64(req_wire.topic_hash, controls.at(0).topic_hash);
    TEST_ASSERT_EQUAL_UINT64(req_wire.tag + 1U, controls.at(0).message_tag);
    assert_request_state(request, false, CY_OK);

    cleanup_case(net, now, { request }, { server_sub }, { client });
}

void test_api_rpc_e2e_r14_retained_unseen_remote_reliable_response_nack()
{
    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK, e2e::sim_net_init(net));
    cy_us_t now = 0;

    static constexpr const char* topic_name = "rpc/r14/topic";
    cy_publisher_t* const        client     = make_client(net, topic_name);
    server_context_t             server{};
    server.responses_per_request  = 0U;
    cy_future_t* const server_sub = make_server_subscriber(net, topic_name, server);

    e2e::set_now(net, now);
    cy_future_t* const request = request_once(client, now, 13U, 1U, 220'000, 220'000);
    TEST_ASSERT_NOT_NULL(request);
    const request_wire_info_t req_wire = last_request_wire(net);

    const auto          payload     = e2e::app_payload_pack(911U, 1U);
    const std::uint64_t remote_seed = e2e::sim_net_node_id(net, e2e::sim_node_a);
    inject_response_wire(net,
                         header_rsp_rel,
                         0x62U,
                         5U,
                         req_wire.topic_hash,
                         req_wire.tag,
                         std::vector<unsigned char>(payload.begin(), payload.end()),
                         now + 1,
                         false,
                         remote_seed);
    const cy_response_t accepted = cy_response_move(request);
    TEST_ASSERT_NOT_NULL(accepted.message.content);
    cy_message_refcount_dec(accepted.message.content);

    cy_future_destroy(request);

    const std::size_t before = e2e::sim_net_captures(net).size();
    inject_response_wire(net,
                         header_rsp_rel,
                         0x63U,
                         6U,
                         req_wire.topic_hash,
                         req_wire.tag,
                         std::vector<unsigned char>(payload.begin(), payload.end()),
                         now + 2);

    const std::vector<response_control_t> controls = response_controls_since(net, before);
    TEST_ASSERT_EQUAL_size_t(1U, controls.size());
    TEST_ASSERT_EQUAL_UINT8(header_rsp_nack, controls.at(0).header_type);
    TEST_ASSERT_EQUAL_UINT64(6U, controls.at(0).seqno);

    cleanup_case(net, now, {}, { server_sub }, { client });
}

void r15_case(const cy_us_t response_timeout, const bool fail_retries)
{
    e2e::fault_plan_t frame_faults{};
    e2e::fault_plan_add_drop(
      frame_faults,
      e2e::fault_predicate_all_of({ e2e::fault_predicate_direction(e2e::sim_node_b, e2e::sim_node_a),
                                    e2e::fault_predicate_header_type(header_msg_ack) }));

    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK, e2e::sim_net_init(net));
    e2e::sim_net_faults_set(net, &frame_faults);
    cy_us_t now = 0;

    static constexpr const char* topic_name = "rpc/r15/topic";
    cy_publisher_t* const        client     = make_client(net, topic_name);
    server_context_t             server{};
    server.responses_per_request  = 0U;
    cy_future_t* const server_sub = make_server_subscriber(net, topic_name, server);

    e2e::set_now(net, now);
    callback_capture_t cap{};
    cy_future_t* const request = request_once(client, now, 14U, 1U, 80'000, response_timeout, on_request_future, &cap);
    TEST_ASSERT_NOT_NULL(request);
    const request_wire_info_t req_wire = last_request_wire(net);

    const auto payload = e2e::app_payload_pack(912U, 1U);
    inject_response_wire(net,
                         header_rsp_be,
                         0U,
                         0U,
                         req_wire.topic_hash,
                         req_wire.tag,
                         std::vector<unsigned char>(payload.begin(), payload.end()),
                         now + 1);
    assert_request_state(request, true, CY_OK);
    const cy_response_t response = cy_response_move(request);
    TEST_ASSERT_NOT_NULL(response.message.content);
    cy_message_refcount_dec(response.message.content);
    assert_request_state(request, false, CY_OK);

    TEST_ASSERT_EQUAL_size_t(1U, cap.total);

    e2e::op_fault_plan_t op_faults{};
    if (fail_retries) {
        for (const auto kind : { e2e::op_kind_t::subject_send, e2e::op_kind_t::unicast_send }) {
            e2e::op_fault_plan_add_fail(op_faults,
                                        CY_ERR_MEDIA,
                                        e2e::op_fault_predicate_all_of({ e2e::op_fault_predicate_node(e2e::sim_node_a),
                                                                         e2e::op_fault_predicate_kind(kind) }));
        }
        e2e::sim_net_op_faults_set(net, &op_faults);
    }

    // The failure of the request publication at 80 ms is not reported because the response has been received.
    // The same applies to the retries that could not be sent.
    const bool expired = response_timeout < 120'000;
    e2e::drive_for(net, now, 120'000, step_us);
    assert_request_state(request, expired, expired ? CY_ERR_LIVENESS : CY_OK);
    TEST_ASSERT_EQUAL_size_t(expired ? 2U : 1U, cap.total);

    e2e::drive_for(net, now, 80'000, step_us);
    assert_request_state(request, true, CY_ERR_LIVENESS);
    TEST_ASSERT_EQUAL_size_t(2U, cap.total);
    TEST_ASSERT_EQUAL_size_t(1U, cap.done_ok);
    TEST_ASSERT_EQUAL_size_t(1U, cap.done_error);

    const bool saw_media = std::ranges::any_of(e2e::sim_net_diag_captures(net), [](const e2e::diag_capture_t& x) {
        return (x.kind == e2e::diag_kind_t::async_error) && (x.node_index == e2e::sim_node_a) &&
               (x.error == CY_ERR_MEDIA);
    });
    TEST_ASSERT_EQUAL(fail_retries, saw_media);

    e2e::sim_net_op_faults_set(net, nullptr);
    e2e::sim_net_faults_set(net, nullptr);
    e2e::sim_net_clear_captures(net);
    cleanup_case(net, now, { request }, { server_sub }, { client });
}

void test_api_rpc_e2e_r15_publish_failure_after_response_is_not_reported()
{
    r15_case(140'000, false);
    r15_case(30'000, false);
    r15_case(140'000, true);
    r15_case(30'000, true);
}

void test_api_rpc_e2e_r16_request_future_allocation_failure_returns_null()
{
    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK, e2e::sim_net_init(net));
    cy_us_t now = 0;

    cy_publisher_t* const client = make_client(net, "rpc/r16/topic");
    install_fail_next_new_alloc(net, e2e::sim_node_a, 1U);
    e2e::set_now(net, now);
    TEST_ASSERT_NULL(request_once(client, now, 15U, 1U, 120'000, 120'000));
    restore_realloc_wrapper();

    cleanup_case(net, now, {}, {}, { client });
}

void test_api_rpc_e2e_r17_server_reliable_response_ack_success()
{
    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK, e2e::sim_net_init(net));
    cy_us_t now = 0;

    static constexpr const char* topic_name = "rpc/r17/topic";
    cy_publisher_t* const        client     = make_client(net, topic_name);
    reliable_server_context_t    server{};
    cy_future_t* const           server_sub = make_server_subscriber_reliable(net, topic_name, server);

    e2e::set_now(net, now);
    const std::size_t  before_controls = e2e::sim_net_captures(net).size();
    cy_future_t* const request         = request_once(client, now, 17U, 1U, 220'000, 220'000);
    TEST_ASSERT_NOT_NULL(request);

    TEST_ASSERT_TRUE(wait_until(net, now, wait_timeout_us, [&server, request]() {
        return (server.futures.size() == 1U) && cy_future_done(request) && cy_future_done(server.futures.front());
    }));
    TEST_ASSERT_EQUAL_size_t(0U, server.submit_failures);
    TEST_ASSERT_EQUAL_size_t(1U, server.request_count);
    assert_request_state(request, true, CY_OK);
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_future_error(server.futures.front()));

    const std::vector<response_control_t> controls = response_controls_since(net, before_controls);
    const bool                            seen_ack =
      std::ranges::any_of(controls, [](const response_control_t& ctl) { return ctl.header_type == header_rsp_ack; });
    TEST_ASSERT_TRUE(seen_ack);
    TEST_ASSERT_EQUAL_UINT64(1U, cy_response_count(request));

    const cy_response_t response = cy_response_move(request);
    TEST_ASSERT_NOT_NULL(response.message.content);
    e2e::app_payload_t payload{};
    TEST_ASSERT_TRUE(unpack_response_payload(response, payload));
    TEST_ASSERT_EQUAL_UINT32(server.response_publisher_id, payload.publisher_id);
    TEST_ASSERT_EQUAL_UINT64(1U, payload.sequence);
    cy_message_refcount_dec(response.message.content);

    cleanup_case(net, now, { request, server.futures.front() }, { server_sub }, { client });
}

void test_api_rpc_e2e_r18_server_reliable_response_nack_after_request_destroy()
{
    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK, e2e::sim_net_init(net));
    cy_us_t now = 0;

    static constexpr const char*       topic_name = "rpc/r18/topic";
    cy_publisher_t* const              client     = make_client(net, topic_name);
    deferred_reliable_server_context_t server{};
    cy_future_t* const                 server_sub = make_server_subscriber_capture_only(net, topic_name, server);

    e2e::set_now(net, now);
    cy_future_t* request = request_once(client, now, 18U, 1U, 220'000, 220'000);
    TEST_ASSERT_NOT_NULL(request);

    TEST_ASSERT_TRUE(wait_until(net, now, wait_timeout_us, [&server]() { return server.captured; }));
    TEST_ASSERT_EQUAL_size_t(1U, server.request_count);
    cy_future_destroy(request);
    request = nullptr;

    e2e::set_now(net, now);
    const auto         payload         = e2e::app_payload_pack(980U, 1U);
    const cy_bytes_t   msg             = { .size = payload.size(), .data = payload.data(), .next = nullptr };
    const std::size_t  before_controls = e2e::sim_net_captures(net).size();
    cy_future_t* const respond_future  = cy_respond_reliable(&server.breadcrumb, now + respond_deadline, msg);
    TEST_ASSERT_NOT_NULL(respond_future);

    TEST_ASSERT_TRUE(wait_until_done(net, now, respond_future, wait_timeout_us));
    TEST_ASSERT_TRUE(cy_future_done(respond_future));
    TEST_ASSERT_EQUAL_INT(CY_ERR_NACK, cy_future_error(respond_future));

    const std::vector<response_control_t> controls = response_controls_since(net, before_controls);
    const bool                            seen_nack =
      std::ranges::any_of(controls, [](const response_control_t& ctl) { return ctl.header_type == header_rsp_nack; });
    TEST_ASSERT_TRUE(seen_nack);

    cleanup_case(net, now, { respond_future }, { server_sub }, { client });
}

void test_api_rpc_e2e_r19_server_reliable_response_ack_blackout_times_out()
{
    e2e::fault_plan_t frame_faults{};
    e2e::fault_plan_add_drop(
      frame_faults,
      e2e::fault_predicate_all_of({ e2e::fault_predicate_direction(e2e::sim_node_a, e2e::sim_node_b),
                                    e2e::fault_predicate_header_type(header_rsp_ack) }));

    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK, e2e::sim_net_init(net));
    e2e::sim_net_faults_set(net, &frame_faults);
    cy_us_t now = 0;

    static constexpr const char* topic_name = "rpc/r19/topic";
    cy_publisher_t* const        client     = make_client(net, topic_name);
    cy_priority_set(client, cy_prio_exceptional); // Ensure retry window fits inside respond deadline.
    reliable_server_context_t server{};
    cy_future_t* const        server_sub = make_server_subscriber_reliable(net, topic_name, server);

    e2e::set_now(net, now);
    const std::size_t  before  = e2e::sim_net_captures(net).size();
    cy_future_t* const request = request_once(client, now, 19U, 1U, 220'000, 220'000);
    TEST_ASSERT_NOT_NULL(request);

    TEST_ASSERT_TRUE(wait_until(net, now, wait_timeout_us, [&server]() {
        return (server.futures.size() == 1U) && cy_future_done(server.futures.front());
    }));
    TEST_ASSERT_TRUE(wait_until_done(net, now, request, wait_timeout_us));
    TEST_ASSERT_EQUAL_size_t(0U, server.submit_failures);
    assert_request_state(request, true, CY_OK);
    TEST_ASSERT_EQUAL_INT(CY_ERR_DELIVERY, cy_future_error(server.futures.front()));
    TEST_ASSERT_EQUAL_UINT64(1U, cy_response_count(request));

    std::size_t rsp_rel_count = 0U;
    for (const e2e::frame_capture_t& cap : e2e::sim_net_captures(net)) {
        if (cap.dropped) {
            continue;
        }
        if ((cap.frame.source == e2e::sim_node_b) && (cap.frame.destination == e2e::sim_node_a) &&
            (cap.frame.header_type == header_rsp_rel)) {
            rsp_rel_count++;
        }
    }
    TEST_ASSERT_TRUE(rsp_rel_count > 1U);
    std::size_t dropped_ack_count = 0U;
    for (const e2e::frame_capture_t& cap : e2e::sim_net_captures(net)) {
        if (!cap.dropped) {
            continue;
        }
        if ((cap.frame.source == e2e::sim_node_a) && (cap.frame.destination == e2e::sim_node_b) &&
            (cap.frame.header_type == header_rsp_ack)) {
            dropped_ack_count++;
        }
    }
    TEST_ASSERT_TRUE(dropped_ack_count > 0U);
    TEST_ASSERT_TRUE(response_controls_since(net, before).empty());

    e2e::sim_net_faults_set(net, nullptr);
    cleanup_case(net, now, { request, server.futures.front() }, { server_sub }, { client });
}

void test_api_rpc_e2e_r20_server_reliable_response_late_ack_does_not_resurrect()
{
    constexpr cy_us_t ack_delay = 260'000;

    e2e::fault_plan_t frame_faults{};
    e2e::fault_plan_add_delay(
      frame_faults,
      ack_delay,
      e2e::fault_predicate_all_of({ e2e::fault_predicate_direction(e2e::sim_node_a, e2e::sim_node_b),
                                    e2e::fault_predicate_header_type(header_rsp_ack) }));

    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK, e2e::sim_net_init(net));
    e2e::sim_net_faults_set(net, &frame_faults);
    cy_us_t now = 0;

    static constexpr const char* topic_name = "rpc/r20/topic";
    cy_publisher_t* const        client     = make_client(net, topic_name);
    cy_priority_set(client, cy_prio_exceptional); // Prevent one-shot mode so delayed ACK arrives after retries fail.
    reliable_server_context_t server{};
    cy_future_t* const        server_sub = make_server_subscriber_reliable(net, topic_name, server);

    e2e::set_now(net, now);
    cy_future_t* const request = request_once(client, now, 20U, 1U, 220'000, 220'000);
    TEST_ASSERT_NOT_NULL(request);

    TEST_ASSERT_TRUE(wait_until(net, now, wait_timeout_us, [&server]() {
        return (server.futures.size() == 1U) && cy_future_done(server.futures.front());
    }));
    TEST_ASSERT_TRUE(wait_until_done(net, now, request, wait_timeout_us));
    TEST_ASSERT_EQUAL_INT(CY_ERR_DELIVERY, cy_future_error(server.futures.front()));

    e2e::drive_for(net, now, ack_delay + 80'000, step_us);
    TEST_ASSERT_TRUE(cy_future_done(server.futures.front()));
    TEST_ASSERT_EQUAL_INT(CY_ERR_DELIVERY, cy_future_error(server.futures.front()));

    e2e::sim_net_faults_set(net, nullptr);
    cleanup_case(net, now, { request, server.futures.front() }, { server_sub }, { client });
}

void test_api_rpc_e2e_r21_server_reliable_response_stream_two_messages()
{
    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK, e2e::sim_net_init(net));
    cy_us_t now = 0;

    static constexpr const char* topic_name = "rpc/r21/topic";
    cy_publisher_t* const        client     = make_client(net, topic_name);
    reliable_server_context_t    server{};
    server.responses_per_request  = 2U;
    cy_future_t* const server_sub = make_server_subscriber_reliable(net, topic_name, server);

    e2e::set_now(net, now);
    const std::size_t  before_controls = e2e::sim_net_captures(net).size();
    cy_future_t* const request         = request_once(client, now, 21U, 1U, 250'000, 250'000);
    TEST_ASSERT_NOT_NULL(request);

    TEST_ASSERT_TRUE(wait_until(net, now, wait_timeout_us, [&server, request]() {
        return (server.futures.size() == 2U) && cy_future_done(server.futures.at(0)) &&
               cy_future_done(server.futures.at(1)) && cy_future_done(request);
    }));
    TEST_ASSERT_EQUAL_size_t(0U, server.submit_failures);
    assert_request_state(request, true, CY_OK);
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_future_error(server.futures.at(0)));
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_future_error(server.futures.at(1)));
    TEST_ASSERT_EQUAL_UINT64(2U, cy_response_count(request));

    const std::vector<response_control_t> controls  = response_controls_since(net, before_controls);
    bool                                  seen_seq0 = false;
    bool                                  seen_seq1 = false;
    for (const response_control_t& ctl : controls) {
        if (ctl.header_type != header_rsp_ack) {
            continue;
        }
        seen_seq0 = seen_seq0 || (ctl.seqno == 0U);
        seen_seq1 = seen_seq1 || (ctl.seqno == 1U);
    }
    TEST_ASSERT_TRUE(seen_seq0);
    TEST_ASSERT_TRUE(seen_seq1);

    const cy_response_t response = cy_response_move(request);
    TEST_ASSERT_NOT_NULL(response.message.content);
    cy_message_refcount_dec(response.message.content);

    cleanup_case(net, now, { request, server.futures.at(0), server.futures.at(1) }, { server_sub }, { client });
}

void test_api_rpc_e2e_r22_response_count_invalid_future_returns_zero()
{
    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK, e2e::sim_net_init(net));
    cy_us_t now = 0;

    cy_publisher_t* const client  = make_client(net, "rpc/r22/topic");
    const auto            payload = e2e::app_payload_pack(22U, 1U);
    const cy_bytes_t      msg     = { .size = payload.size(), .data = payload.data(), .next = nullptr };

    TEST_ASSERT_EQUAL_UINT64(0U, cy_response_count(nullptr));

    e2e::set_now(net, now);
    cy_future_t* const publish = cy_publish_reliable(client, now + 100'000, msg);
    TEST_ASSERT_NOT_NULL(publish);
    TEST_ASSERT_EQUAL_UINT64(0U, cy_response_count(publish));
    cy_future_destroy(publish);

    cleanup_case(net, now, {}, {}, { client });
}

void test_api_rpc_e2e_r23_respond_reliable_argument_validation()
{
    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK, e2e::sim_net_init(net));
    cy_us_t now = 0;

    static constexpr const char*       topic_name = "rpc/r23/topic";
    cy_publisher_t* const              client     = make_client(net, topic_name);
    deferred_reliable_server_context_t server{};
    cy_future_t* const                 server_sub = make_server_subscriber_capture_only(net, topic_name, server);

    e2e::set_now(net, now);
    cy_future_t* const request = request_once(client, now, 23U, 1U, 220'000, 220'000);
    TEST_ASSERT_NOT_NULL(request);
    TEST_ASSERT_TRUE(wait_until(net, now, wait_timeout_us, [&server]() { return server.captured; }));

    const auto       payload = e2e::app_payload_pack(923U, 1U);
    const cy_bytes_t msg     = { .size = payload.size(), .data = payload.data(), .next = nullptr };
    const cy_bytes_t bad     = { .size = 1U, .data = nullptr, .next = nullptr };
    const cy_bytes_t empty   = { .size = 0U, .data = nullptr, .next = nullptr };

    TEST_ASSERT_EQUAL_INT(CY_ERR_ARGUMENT, cy_respond(nullptr, now + respond_deadline, msg));
    cy_breadcrumb_t invalid = server.breadcrumb;
    invalid.cy              = nullptr;
    TEST_ASSERT_EQUAL_INT(CY_ERR_ARGUMENT, cy_respond(&invalid, now + respond_deadline, msg));
    TEST_ASSERT_EQUAL_INT(CY_ERR_ARGUMENT, cy_respond(&server.breadcrumb, -1, msg));
    cy_breadcrumb_t empty_best_effort = server.breadcrumb;
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_respond(&empty_best_effort, now + respond_deadline, empty));

    TEST_ASSERT_NULL(cy_respond_reliable(nullptr, now + respond_deadline, msg));

    invalid    = server.breadcrumb;
    invalid.cy = nullptr;
    TEST_ASSERT_NULL(cy_respond_reliable(&invalid, now + respond_deadline, msg));

    invalid                 = server.breadcrumb;
    const auto bad_priority = static_cast<std::uint8_t>(CY_PRIO_COUNT);
    std::memcpy(&invalid.priority, &bad_priority, sizeof(bad_priority));
    TEST_ASSERT_NULL(cy_respond_reliable(&invalid, now + respond_deadline, msg));

    TEST_ASSERT_NULL(cy_respond_reliable(&server.breadcrumb, -1, msg));
    TEST_ASSERT_NULL(cy_respond_reliable(&server.breadcrumb, now + respond_deadline, bad));
    cy_breadcrumb_t    empty_reliable_breadcrumb = server.breadcrumb;
    cy_future_t* const empty_reliable = cy_respond_reliable(&empty_reliable_breadcrumb, now + respond_deadline, empty);
    TEST_ASSERT_NOT_NULL(empty_reliable);
    cy_future_destroy(empty_reliable);

    cleanup_case(net, now, { request }, { server_sub }, { client });
}

void test_api_rpc_e2e_r24_respond_reliable_allocation_failures()
{
    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK, e2e::sim_net_init(net));
    cy_us_t now = 0;

    static constexpr const char*       topic_name = "rpc/r24/topic";
    cy_publisher_t* const              client     = make_client(net, topic_name);
    deferred_reliable_server_context_t server{};
    cy_future_t* const                 server_sub = make_server_subscriber_capture_only(net, topic_name, server);

    e2e::set_now(net, now);
    cy_future_t* const request = request_once(client, now, 24U, 1U, 220'000, 220'000);
    TEST_ASSERT_NOT_NULL(request);
    TEST_ASSERT_TRUE(wait_until(net, now, wait_timeout_us, [&server]() { return server.captured; }));

    const auto       payload = e2e::app_payload_pack(924U, 1U);
    const cy_bytes_t msg     = { .size = payload.size(), .data = payload.data(), .next = nullptr };

    cy_breadcrumb_t breadcrumb = server.breadcrumb;
    breadcrumb.priority        = cy_prio_exceptional; // Ensure non-one-shot path exists for bytes_dup().

    install_fail_next_new_alloc(net, e2e::sim_node_b, 1U); // Fail future_new().
    TEST_ASSERT_NULL(cy_respond_reliable(&breadcrumb, now + 220'000, msg));
    restore_realloc_wrapper();

    install_fail_new_alloc_after(net, e2e::sim_node_b, 1U, 1U); // Skip future_new(), fail bytes_dup().
    TEST_ASSERT_NULL(cy_respond_reliable(&breadcrumb, now + 220'000, msg));
    restore_realloc_wrapper();

    cleanup_case(net, now, { request }, { server_sub }, { client });
}

void test_api_rpc_e2e_r25_respond_reliable_tag_exhaustion_returns_null()
{
    e2e::fault_plan_t frame_faults{};
    e2e::fault_plan_add_drop(
      frame_faults,
      e2e::fault_predicate_all_of({ e2e::fault_predicate_direction(e2e::sim_node_a, e2e::sim_node_b),
                                    e2e::fault_predicate_header_type(header_rsp_ack) }));
    e2e::fault_plan_add_drop(
      frame_faults,
      e2e::fault_predicate_all_of({ e2e::fault_predicate_direction(e2e::sim_node_a, e2e::sim_node_b),
                                    e2e::fault_predicate_header_type(header_rsp_nack) }));

    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK, e2e::sim_net_init(net));
    e2e::sim_net_faults_set(net, &frame_faults);
    cy_us_t now = 0;

    static constexpr const char*       topic_name = "rpc/r25/topic";
    cy_publisher_t* const              client     = make_client(net, topic_name);
    deferred_reliable_server_context_t server{};
    cy_future_t* const                 server_sub = make_server_subscriber_capture_only(net, topic_name, server);

    e2e::set_now(net, now);
    cy_future_t* const request = request_once(client, now, 25U, 1U, 220'000, 220'000);
    TEST_ASSERT_NOT_NULL(request);
    TEST_ASSERT_TRUE(wait_until(net, now, wait_timeout_us, [&server]() { return server.captured; }));

    const auto       payload  = e2e::app_payload_pack(925U, 1U);
    const cy_bytes_t msg      = { .size = payload.size(), .data = payload.data(), .next = nullptr };
    const cy_us_t    deadline = now + 120'000;

    std::vector<cy_future_t*> respond_futures{};
    respond_futures.reserve(256U);
    for (std::size_t i = 0U; i < 256U; i++) {
        cy_breadcrumb_t    breadcrumb = server.breadcrumb;
        cy_future_t* const fut        = cy_respond_reliable(&breadcrumb, deadline, msg);
        TEST_ASSERT_NOT_NULL(fut);
        respond_futures.push_back(fut);
    }

    cy_breadcrumb_t overflow = server.breadcrumb;
    TEST_ASSERT_NULL(cy_respond_reliable(&overflow, deadline, msg));

    e2e::sim_net_faults_set(net, nullptr);
    std::vector<cy_future_t*> cleanup_futures{ request };
    cleanup_futures.insert(cleanup_futures.end(), respond_futures.begin(), respond_futures.end());
    cleanup_case(net, now, cleanup_futures, { server_sub }, { client });
}

void test_api_rpc_e2e_r26_respond_reliable_retransmit_media_error_notifies_then_times_out()
{
    e2e::fault_plan_t frame_faults{};
    e2e::fault_plan_add_drop(
      frame_faults,
      e2e::fault_predicate_all_of({ e2e::fault_predicate_direction(e2e::sim_node_a, e2e::sim_node_b),
                                    e2e::fault_predicate_header_type(header_rsp_ack) }));

    e2e::op_fault_plan_t op_faults{};
    e2e::op_fault_plan_add_fail(op_faults,
                                CY_ERR_MEDIA,
                                e2e::op_fault_predicate_all_of(
                                  { e2e::op_fault_predicate_node(e2e::sim_node_b),
                                    e2e::op_fault_predicate_kind(e2e::op_kind_t::unicast_send),
                                    e2e::op_fault_predicate_deadline(30'000, std::numeric_limits<cy_us_t>::max()) }));

    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK, e2e::sim_net_init(net));
    e2e::sim_net_faults_set(net, &frame_faults);
    cy_us_t now = 0;

    static constexpr const char*       topic_name = "rpc/r26/topic";
    cy_publisher_t* const              client     = make_client(net, topic_name);
    deferred_reliable_server_context_t server{};
    cy_future_t* const                 server_sub = make_server_subscriber_capture_only(net, topic_name, server);

    e2e::set_now(net, now);
    cy_future_t* const request = request_once(client, now, 26U, 1U, 220'000, 220'000);
    TEST_ASSERT_NOT_NULL(request);
    TEST_ASSERT_TRUE(wait_until(net, now, wait_timeout_us, [&server]() { return server.captured; }));

    cy_breadcrumb_t breadcrumb = server.breadcrumb;
    breadcrumb.priority        = cy_prio_exceptional;
    const auto       payload   = e2e::app_payload_pack(926U, 1U);
    const cy_bytes_t msg       = { .size = payload.size(), .data = payload.data(), .next = nullptr };

    cy_future_t* const respond = cy_respond_reliable(&breadcrumb, now + 220'000, msg);
    TEST_ASSERT_NOT_NULL(respond);
    future_event_capture_t cap{};
    cy_user_context_t      ctx = CY_USER_CONTEXT_EMPTY;
    ctx.ptr[0]                 = &cap;
    cy_future_context_set(respond, ctx);
    cy_future_callback_set(respond, on_future_event);

    e2e::sim_net_op_faults_set(net, &op_faults);

    TEST_ASSERT_TRUE(wait_until_done(net, now, respond, wait_timeout_us));
    TEST_ASSERT_TRUE(cy_future_done(respond));
    TEST_ASSERT_EQUAL_INT(CY_ERR_DELIVERY, cy_future_error(respond));
    TEST_ASSERT_TRUE(cap.saw_pending_media);
    TEST_ASSERT_TRUE(cap.saw_done_delivery);

    const auto& diag_caps = e2e::sim_net_diag_captures(net);
    TEST_ASSERT_TRUE(!diag_caps.empty());
    const bool saw_media_async = std::ranges::any_of(diag_caps, [](const e2e::diag_capture_t& err) {
        return (err.kind == e2e::diag_kind_t::async_error) && (err.node_index == e2e::sim_node_b) &&
               (err.error == CY_ERR_MEDIA);
    });
    TEST_ASSERT_TRUE(saw_media_async);

    e2e::sim_net_op_faults_set(net, nullptr);
    e2e::sim_net_faults_set(net, nullptr);
    e2e::sim_net_clear_captures(net); // Ignore expected async media-error diagnostics from this scenario.
    cleanup_case(net, now, { request, respond }, { server_sub }, { client });
}

void test_api_rpc_e2e_r27_respond_reliable_lag_paths()
{
    const auto run_case = [](const cy_us_t lag_offset_from_deadline, const bool expect_pending_lag) {
        e2e::fault_plan_t frame_faults{};
        e2e::fault_plan_add_drop(
          frame_faults,
          e2e::fault_predicate_all_of({ e2e::fault_predicate_direction(e2e::sim_node_a, e2e::sim_node_b),
                                        e2e::fault_predicate_header_type(header_rsp_ack) }));

        e2e::sim_net_t net{};
        TEST_ASSERT_EQUAL_INT(CY_OK, e2e::sim_net_init(net));
        e2e::sim_net_faults_set(net, &frame_faults);
        cy_us_t now = 0;

        static constexpr const char*       topic_name = "rpc/r27/topic";
        cy_publisher_t* const              client     = make_client(net, topic_name);
        deferred_reliable_server_context_t server{};
        cy_future_t* const                 server_sub = make_server_subscriber_capture_only(net, topic_name, server);

        e2e::set_now(net, now);
        cy_future_t* const request = request_once(client, now, 27U, 1U, 220'000, 220'000);
        TEST_ASSERT_NOT_NULL(request);
        TEST_ASSERT_TRUE(wait_until(net, now, wait_timeout_us, [&server]() { return server.captured; }));

        cy_breadcrumb_t breadcrumb = server.breadcrumb;
        breadcrumb.priority        = cy_prio_exceptional;
        const auto       payload   = e2e::app_payload_pack(927U, 1U);
        const cy_bytes_t msg       = { .size = payload.size(), .data = payload.data(), .next = nullptr };

        const cy_us_t      respond_deadline_local = now + 600'000;
        cy_future_t* const respond                = cy_respond_reliable(&breadcrumb, respond_deadline_local, msg);
        TEST_ASSERT_NOT_NULL(respond);
        future_event_capture_t cap{};
        cy_user_context_t      ctx = CY_USER_CONTEXT_EMPTY;
        ctx.ptr[0]                 = &cap;
        cy_future_context_set(respond, ctx);
        cy_future_callback_set(respond, on_future_event);

        // Force scheduler lag deterministically by jumping the simulated clock forward.
        now = respond_deadline_local + lag_offset_from_deadline;
        e2e::set_now(net, now);
        TEST_ASSERT_EQUAL_INT(CY_OK, e2e::drive_round(net, now, now));
        now += step_us;

        TEST_ASSERT_TRUE(wait_until_done(net, now, respond, wait_timeout_us));
        TEST_ASSERT_TRUE(cy_future_done(respond));
        TEST_ASSERT_EQUAL_INT(CY_ERR_DELIVERY, cy_future_error(respond));
        TEST_ASSERT_EQUAL_INT(expect_pending_lag ? 1 : 0, cap.saw_pending_lag ? 1 : 0);
        TEST_ASSERT_TRUE(cap.saw_done_delivery);

        e2e::sim_net_faults_set(net, nullptr);
        cleanup_case(net, now, { request, respond }, { server_sub }, { client });
    };

    run_case(-10'000, true);  // Timeout fires late but still before deadline.
    run_case(+10'000, false); // Timeout fires after deadline: immediate completion branch.
}

void test_api_rpc_e2e_r28_request_introspection_and_borrow_contract()
{
    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK, e2e::sim_net_init(net));
    cy_us_t now = 0;

    static constexpr const char* topic_name = "rpc/r28/topic";
    cy_publisher_t* const        client     = make_client(net, topic_name);
    server_context_t             server{};
    cy_future_t* const           server_sub = make_server_subscriber(net, topic_name, server);

    e2e::set_now(net, now);
    cy_future_t* const request = request_once(client, now, 28U, 1U, 220'000, 220'000);
    TEST_ASSERT_NOT_NULL(request);
    TEST_ASSERT_TRUE(cy_is_request(request));
    TEST_ASSERT_FALSE(cy_is_request(nullptr));

    const auto         payload = e2e::app_payload_pack(28U, 2U);
    const cy_bytes_t   msg     = { .size = payload.size(), .data = payload.data(), .next = nullptr };
    cy_future_t* const publish = cy_publish_reliable(client, now + 220'000, msg);
    TEST_ASSERT_NOT_NULL(publish);
    TEST_ASSERT_FALSE(cy_is_request(publish));

    cy_future_t* const subscriber = cy_subscribe(e2e::sim_net_cy(net, e2e::sim_node_a), cy_str("rpc/r28/sub"), 64U);
    TEST_ASSERT_NOT_NULL(subscriber);
    TEST_ASSERT_FALSE(cy_is_request(subscriber));

    TEST_ASSERT_TRUE(wait_until_done(net, now, request, wait_timeout_us));
    assert_request_state(request, true, CY_OK);
    TEST_ASSERT_EQUAL_UINT64(1U, cy_response_count(request));

    const cy_response_t borrow_1 = cy_response_borrow(request);
    const cy_response_t borrow_2 = cy_response_borrow(request);
    TEST_ASSERT_NOT_NULL(borrow_1.message.content);
    TEST_ASSERT_NOT_NULL(borrow_2.message.content);
    TEST_ASSERT_TRUE(borrow_1.message.content == borrow_2.message.content);
    TEST_ASSERT_TRUE(cy_future_done(request));
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_future_error(request));

    e2e::app_payload_t unpacked{};
    TEST_ASSERT_TRUE(unpack_response_payload(borrow_1, unpacked));
    TEST_ASSERT_EQUAL_UINT32(server.response_publisher_id, unpacked.publisher_id);
    TEST_ASSERT_EQUAL_UINT64(1U, unpacked.sequence);

    const cy_response_t moved = cy_response_move(request);
    TEST_ASSERT_NOT_NULL(moved.message.content);
    TEST_ASSERT_TRUE(moved.message.content == borrow_1.message.content);
    cy_message_refcount_dec(moved.message.content);

    TEST_ASSERT_FALSE(cy_future_done(request));
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_future_error(request));
    TEST_ASSERT_NULL(cy_response_borrow(request).message.content);
    TEST_ASSERT_NULL(cy_response_borrow(publish).message.content);

    cleanup_case(net, now, { request, publish }, { server_sub, subscriber }, { client });
}

// Every byte of the headers is checked, including the retransmissions and the acknowledgements.
// The last seqno is still usable, and then the stream ends instead of starting over.
void test_api_rpc_e2e_r36_response_header_layout_and_seqno_exhaustion()
{
    struct seqno_case_t final
    {
        std::uint64_t                seqno;
        std::array<unsigned char, 5> bytes;
    };
    constexpr std::uint64_t last_seqno = 0xFF'FFFF'FFFFU;
    for (const bool reliable : { false, true }) {
        std::size_t       rsp_rel_count = 0U;
        e2e::fault_plan_t faults{};
        e2e::fault_plan_add_drop(faults, [&rsp_rel_count](const e2e::frame_info_t& f) { // Lose every first attempt.
            return (f.header_type == header_rsp_rel) && ((rsp_rel_count++ % 2U) == 0U);
        });
        e2e::sim_net_t net{};
        TEST_ASSERT_EQUAL_INT(CY_OK, e2e::sim_net_init(net));
        e2e::sim_net_faults_set(net, &faults);
        cy_us_t now = 0;

        static constexpr const char*       topic_name = "rpc/r36/topic";
        cy_publisher_t* const              client     = make_client(net, topic_name);
        deferred_reliable_server_context_t server{};
        cy_future_t* const                 server_sub = make_server_subscriber_capture_only(net, topic_name, server);
        e2e::set_now(net, now);
        cy_future_t* const request = request_once(client, now, 36U, 1U, 220'000, 10'000'000);
        TEST_ASSERT_NOT_NULL(request);
        TEST_ASSERT_TRUE(wait_until(net, now, wait_timeout_us, [&server]() { return server.captured; }));
        server.breadcrumb.priority = cy_prio_exceptional; // Retry sooner.

        const auto       payload = e2e::app_payload_pack(936U, 1U);
        const cy_bytes_t msg     = { .size = payload.size(), .data = payload.data(), .next = nullptr };
        std::size_t      checked = 0U;
        const auto       expect  = [&](const std::uint8_t type, const std::uint8_t tag, const seqno_case_t& c) {
            std::vector<unsigned char> expected(header_size, 0U);
            expected.at(0) = type;
            expected.at(1) = tag;
            (void)std::ranges::copy(c.bytes, expected.begin() + 2);
            write_u64(&expected.at(8), server.breadcrumb.topic_hash);
            write_u64(&expected.at(16), server.breadcrumb.message_tag);
            if ((type == header_rsp_be) || (type == header_rsp_rel)) {
                expected.insert(expected.end(), payload.begin(), payload.end());
            }
            const auto& captures = e2e::sim_net_captures(net);
            while ((checked < captures.size()) && ((captures.at(checked).frame.header_type < header_rsp_be) ||
                                                   (captures.at(checked).frame.header_type > header_rsp_nack))) {
                checked++;
            }
            TEST_ASSERT_TRUE(checked < captures.size());
            const std::vector<unsigned char>& wire = captures.at(checked).frame.wire;
            TEST_ASSERT_EQUAL_size_t(expected.size(), wire.size());
            TEST_ASSERT_EQUAL_UINT8_ARRAY(expected.data(), wire.data(), expected.size());
            checked++;
        };
        const auto respond_reliable = [&]() {
            cy_future_t* const fut = cy_respond_reliable(&server.breadcrumb, now + respond_deadline, msg);
            TEST_ASSERT_NOT_NULL(fut);
            TEST_ASSERT_TRUE(wait_until_done(net, now, fut, wait_timeout_us));
            const cy_err_t out = cy_future_error(fut);
            cy_future_destroy(fut);
            return out;
        };
        static const std::array<seqno_case_t, 4> cases = { {
          { .seqno = 0U, .bytes = { 0x00U, 0x00U, 0x00U, 0x00U, 0x00U } },
          { .seqno = 1U, .bytes = { 0x01U, 0x00U, 0x00U, 0x00U, 0x00U } },
          { .seqno = 0x12'3456'789AU, .bytes = { 0x9AU, 0x78U, 0x56U, 0x34U, 0x12U } },
          { .seqno = last_seqno, .bytes = { 0xFFU, 0xFFU, 0xFFU, 0xFFU, 0xFFU } },
        } };
        for (const seqno_case_t& c : cases) {
            e2e::set_now(net, now);
            server.breadcrumb.seqno = c.seqno;
            if (reliable) {
                TEST_ASSERT_EQUAL_INT(CY_OK, respond_reliable());
                expect(header_rsp_rel, 0U, c);
                expect(header_rsp_rel, 0U, c); // The retransmission is identical.
                expect(header_rsp_ack, 0U, c);
            } else {
                TEST_ASSERT_EQUAL_INT(CY_OK, cy_respond(&server.breadcrumb, now + respond_deadline, msg));
                TEST_ASSERT_EQUAL_INT(CY_OK, e2e::drive_round(net, now, now));
                expect(header_rsp_be, 0xFFU, c);
            }
            TEST_ASSERT_EQUAL_UINT64(c.seqno + 1U, server.breadcrumb.seqno);
            TEST_ASSERT_EQUAL_UINT64(c.seqno, cy_response_borrow(request).seqno);
        }
        TEST_ASSERT_EQUAL_UINT64(cases.size(), cy_response_count(request));

        const std::size_t frames = e2e::sim_net_captures(net).size();
        for (std::size_t i = 0U; i < 2U; i++) { // The last seqno has been used above.
            TEST_ASSERT_EQUAL_INT(CY_ERR_ARGUMENT, cy_respond(&server.breadcrumb, now + respond_deadline, msg));
            TEST_ASSERT_NULL(cy_respond_reliable(&server.breadcrumb, now + respond_deadline, msg));
            TEST_ASSERT_EQUAL_UINT64(last_seqno + 1U, server.breadcrumb.seqno);
        }
        TEST_ASSERT_EQUAL_size_t(frames, e2e::sim_net_captures(net).size());

        cy_future_destroy(request);
        if (reliable) {
            const seqno_case_t unseen = { .seqno = 0x12'3456'789BU, .bytes = { 0x9BU, 0x78U, 0x56U, 0x34U, 0x12U } };
            e2e::set_now(net, now);
            server.breadcrumb.seqno = unseen.seqno;
            TEST_ASSERT_EQUAL_INT(CY_ERR_NACK, respond_reliable());
            expect(header_rsp_rel, 0U, unseen);
            expect(header_rsp_rel, 0U, unseen);
            expect(header_rsp_nack, 0U, unseen);
        }

        e2e::sim_net_faults_set(net, nullptr);
        cleanup_case(net, now, {}, { server_sub }, { client });
    }
}

// The remaining time decreases with each attempt. Best-effort responses are never retransmitted.
void test_api_rpc_e2e_r38_response_log_timeout()
{
    struct timeout_case_t final
    {
        cy_us_t      remaining;
        std::uint8_t log_timeout;
    };
    static const std::array<timeout_case_t, 11> cases = { {
      { .remaining = 0, .log_timeout = 0U },
      { .remaining = 1, .log_timeout = 0U },
      { .remaining = 1'000'000, .log_timeout = 0U },
      { .remaining = 1'000'001, .log_timeout = 1U },
      { .remaining = 3'000'000, .log_timeout = 1U },
      { .remaining = 3'000'001, .log_timeout = 2U },
      { .remaining = 7'000'000, .log_timeout = 2U },
      { .remaining = 7'000'001, .log_timeout = 3U },
      { .remaining = 32'767'000'000, .log_timeout = 14U },
      { .remaining = 32'767'000'001, .log_timeout = 15U },
      { .remaining = 65'535'000'001, .log_timeout = 15U }, // Capped.
    } };
    std::vector<e2e::frame_info_t>              frames{};
    e2e::fault_plan_t                           faults{};
    e2e::fault_plan_add_drop(faults, [&frames](const e2e::frame_info_t& f) {
        const bool response = (f.header_type == header_rsp_be) || (f.header_type == header_rsp_rel);
        if (response) {
            frames.push_back(f);
        }
        return response;
    });
    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK, e2e::sim_net_init(net));
    e2e::sim_net_faults_set(net, &faults);
    cy_us_t now = 5'000'000;
    e2e::set_now(net, now);

    cy_t* const cy = e2e::sim_net_cy(net, e2e::sim_node_a);
    cy_ack_timeout_default_set(cy, 100'000, 100'000);
    cy_breadcrumb_t breadcrumb{};
    breadcrumb.cy          = cy;
    breadcrumb.priority    = cy_prio_exceptional;
    breadcrumb.remote_id   = e2e::sim_net_node_id(net, e2e::sim_node_b);
    breadcrumb.topic_hash  = 38U;
    breadcrumb.message_tag = 83U;

    const auto       payload = e2e::app_payload_pack(938U, 1U);
    const cy_bytes_t msg     = { .size = payload.size(), .data = payload.data(), .next = nullptr };
    for (const timeout_case_t& c : cases) {
        const std::size_t  before = frames.size();
        cy_future_t* const fut    = cy_respond_reliable(&breadcrumb, now + c.remaining, msg);
        TEST_ASSERT_NOT_NULL(fut);
        cy_future_destroy(fut);
        TEST_ASSERT_EQUAL_INT(CY_OK, cy_respond(&breadcrumb, now + c.remaining, msg));
        TEST_ASSERT_EQUAL_size_t(before + 2U, frames.size());
        TEST_ASSERT_EQUAL_UINT8(c.log_timeout, frames.at(before).wire.at(7));
        TEST_ASSERT_EQUAL_UINT8(0U, frames.at(before + 1U).wire.at(7));
    }

    const std::size_t  before   = frames.size();
    const cy_us_t      deadline = now + 8'000'000;
    cy_future_t* const fut      = cy_respond_reliable(&breadcrumb, deadline, msg);
    TEST_ASSERT_NOT_NULL(fut);
    e2e::drive_for(net, now, 8'100'000, step_us);
    TEST_ASSERT_EQUAL_INT(CY_ERR_DELIVERY, cy_future_error(fut));
    std::array<std::size_t, 4> histogram{};
    for (std::size_t i = before; i < frames.size(); i++) {
        const cy_us_t      remaining = deadline - frames.at(i).send_time;
        const std::uint8_t expected =
          (remaining > 7'000'000) ? 3U : ((remaining > 3'000'000) ? 2U : ((remaining > 1'000'000) ? 1U : 0U));
        TEST_ASSERT_EQUAL_UINT8(expected, frames.at(i).wire.at(7));
        histogram.at(expected)++;
    }
    TEST_ASSERT_TRUE(std::ranges::all_of(histogram, [](const std::size_t x) { return x > 1U; }));

    e2e::sim_net_faults_set(net, nullptr);
    cleanup_case(net, now, { fut }, {}, {});
}

// The reserved bits follow the seqno, so they must not affect it.
void test_api_rpc_e2e_r37_reserved_bits_are_ignored()
{
    constexpr std::uint64_t seqno = 0x12'3456'789AU;
    e2e::fault_plan_t       faults{};
    e2e::fault_plan_add_drop(faults, e2e::fault_predicate_header_type(header_rsp_rel));
    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK, e2e::sim_net_init(net));
    e2e::sim_net_faults_set(net, &faults);
    cy_us_t now = 0;

    static constexpr const char* topic_name = "rpc/r37/topic";
    cy_publisher_t* const        client     = make_client(net, topic_name);
    server_context_t             server{};
    server.responses_per_request  = 0U;
    cy_future_t* const server_sub = make_server_subscriber(net, topic_name, server);
    e2e::set_now(net, now);
    cy_future_t* const request = request_once(client, now, 37U, 1U, 220'000, 220'000);
    TEST_ASSERT_NOT_NULL(request);
    const request_wire_info_t req_wire = last_request_wire(net);

    // Responses.
    const auto                       payload = e2e::app_payload_pack(937U, 1U);
    const std::vector<unsigned char> body(payload.begin(), payload.end());
    const std::size_t                before = e2e::sim_net_captures(net).size();
    for (const std::uint8_t type : { header_rsp_be, header_rsp_rel }) {
        const std::uint64_t expected = seqno + ((type == header_rsp_rel) ? 1U : 0U);
        inject_response_wire(
          net, type, 0x37U, expected, req_wire.topic_hash, req_wire.tag, body, now + 1, false, 0U, 0xF0U);
        const cy_response_t response = cy_response_move(request);
        TEST_ASSERT_NOT_NULL(response.message.content);
        TEST_ASSERT_EQUAL_UINT64(expected, response.seqno);
        cy_message_refcount_dec(response.message.content);
    }
    const std::vector<response_control_t> controls = response_controls_since(net, before);
    TEST_ASSERT_EQUAL_size_t(1U, controls.size());
    TEST_ASSERT_EQUAL_UINT8(header_rsp_ack, controls.at(0).header_type);
    TEST_ASSERT_EQUAL_UINT64(seqno + 1U, controls.at(0).seqno);
    TEST_ASSERT_EQUAL_UINT8(0U, e2e::sim_net_captures(net).back().frame.wire.at(7U)); // Not echoed.

    // Acknowledgements; the same node acts as a server here.
    const cy_bytes_t msg = { .size = body.size(), .data = body.data(), .next = nullptr };
    for (const std::uint8_t type : { header_rsp_ack, header_rsp_nack }) {
        cy_breadcrumb_t breadcrumb{};
        breadcrumb.cy          = e2e::sim_net_cy(net, e2e::sim_node_a);
        breadcrumb.priority    = cy_prio_nominal;
        breadcrumb.remote_id   = e2e::sim_net_node_id(net, e2e::sim_node_b);
        breadcrumb.topic_hash  = 37U;
        breadcrumb.message_tag = 73U;
        breadcrumb.seqno       = seqno;
        cy_future_t* const fut = cy_respond_reliable(&breadcrumb, now + respond_deadline, msg);
        TEST_ASSERT_NOT_NULL(fut);
        inject_response_wire(net, type, 0U, seqno, 37U, 73U, {}, now + 1, false, 0U, 0xFFU);
        TEST_ASSERT_TRUE(cy_future_done(fut));
        TEST_ASSERT_EQUAL_INT((type == header_rsp_ack) ? CY_OK : CY_ERR_NACK, cy_future_error(fut));
        cy_future_destroy(fut);
    }

    e2e::sim_net_faults_set(net, nullptr);
    cleanup_case(net, now, { request }, { server_sub }, { client });
}

void test_rpc_on_pinned_topic()
{
    e2e::sim_net_t net{};
    TEST_ASSERT_EQUAL_INT(CY_OK, e2e::sim_net_init(net));
    cy_us_t now = 0;

    // Node A is the client with a pinned subject-ID.
    static constexpr const char* topic_name = "rpc/svc#300";
    cy_publisher_t* const client = cy_advertise_client(e2e::sim_net_cy(net, e2e::sim_node_a), cy_str(topic_name), 128U);
    TEST_ASSERT_NOT_NULL(client);
    cy_ack_timeout_set(client, ack_timeout_us, 0);

    // Node B is the server subscribing to the same pinned topic.
    server_context_t   server{};
    cy_future_t* const server_sub = cy_subscribe(e2e::sim_net_cy(net, e2e::sim_node_b), cy_str(topic_name), 128U);
    TEST_ASSERT_NOT_NULL(server_sub);
    cy_user_context_t ctx = CY_USER_CONTEXT_EMPTY;
    ctx.ptr[0]            = &server;
    cy_future_context_set(server_sub, ctx);
    cy_future_callback_set(server_sub, on_server_request);

    // Drive rounds until topic allocation converges.
    e2e::drive_for(net, now, 200'000, step_us);

    // Node A sends a request.
    e2e::set_now(net, now);
    cy_future_t* const request = request_once(client, now, 1U, 1U, 200'000, 200'000);
    TEST_ASSERT_NOT_NULL(request);

    // Drive rounds until B receives the request and responds.
    TEST_ASSERT_TRUE(wait_until_done(net, now, request, wait_timeout_us));
    assert_request_state(request, true, CY_OK);
    TEST_ASSERT_EQUAL_size_t(1U, server.request_count);
    TEST_ASSERT_EQUAL_UINT8(CY_OK, server.first_respond_error);

    // Verify the response was received correctly.
    const cy_response_t response = cy_response_move(request);
    TEST_ASSERT_NOT_NULL(response.message.content);
    TEST_ASSERT_EQUAL_UINT64(e2e::sim_net_node_id(net, e2e::sim_node_b), response.remote_id);
    e2e::app_payload_t payload{};
    TEST_ASSERT_TRUE(unpack_response_payload(response, payload));
    TEST_ASSERT_EQUAL_UINT32(server.response_publisher_id, payload.publisher_id);
    TEST_ASSERT_EQUAL_UINT64(1U, payload.sequence);
    cy_message_refcount_dec(response.message.content);

    cleanup_case(net, now, { request }, { server_sub }, { client });
}

} // namespace

extern "C" void setUp()
{
    restore_realloc_wrapper();
    TEST_ASSERT_EQUAL_size_t(0U, cy_test_message_live_count());
    cy_test_message_reset_counters();
}

extern "C" void tearDown()
{
    restore_realloc_wrapper();
    TEST_ASSERT_EQUAL_size_t(0U, cy_test_message_live_count());
}

int main()
{
    UNITY_BEGIN();
    RUN_TEST(test_api_rpc_e2e_r01_argument_validation);
    RUN_TEST(test_api_rpc_e2e_r02_single_response_success_and_move_semantics);
    RUN_TEST(test_api_rpc_e2e_r03_stream_overwrite_latest_wins);
    RUN_TEST(test_api_rpc_e2e_r04_failure_then_late_success_transition);
    RUN_TEST(test_api_rpc_e2e_r05_reliable_response_ack_and_duplicate_ack);
    RUN_TEST(test_api_rpc_e2e_r06_old_response_is_ignored_and_unknown_is_nacked);
    RUN_TEST(test_api_rpc_e2e_r31_late_response_does_not_end_the_stream);
    RUN_TEST(test_api_rpc_e2e_r32_response_retransmission_interval_is_limited);
    RUN_TEST(test_api_rpc_e2e_r35_single_response_attempt_is_not_aborted_early);
    RUN_TEST(test_api_rpc_e2e_r33_slow_response_is_acked_in_time);
    RUN_TEST(test_api_rpc_e2e_r34_slow_response_does_not_trip_liveness);
    RUN_TEST(test_api_rpc_e2e_r29_retained_solo_ack_and_nack);
    RUN_TEST(test_api_rpc_e2e_r30_retained_ack_outlives_long_lived_client);
    RUN_TEST(test_api_rpc_e2e_r07_retained_ack_seen_nack_unseen);
    RUN_TEST(test_api_rpc_e2e_r08_multicast_response_is_rejected);
    RUN_TEST(test_api_rpc_e2e_r09_request_callback_status_transitions);
    RUN_TEST(test_api_rpc_e2e_r10_initial_publish_failure_returns_null);
    RUN_TEST(test_api_rpc_e2e_r11_request_publish_fails_without_response);
    RUN_TEST(test_api_rpc_e2e_r12_concurrent_requests_are_correlated);
    RUN_TEST(test_api_rpc_e2e_r13_reliable_response_unknown_request_tag_nack);
    RUN_TEST(test_api_rpc_e2e_r14_retained_unseen_remote_reliable_response_nack);
    RUN_TEST(test_api_rpc_e2e_r15_publish_failure_after_response_is_not_reported);
    RUN_TEST(test_api_rpc_e2e_r16_request_future_allocation_failure_returns_null);
    RUN_TEST(test_api_rpc_e2e_r17_server_reliable_response_ack_success);
    RUN_TEST(test_api_rpc_e2e_r18_server_reliable_response_nack_after_request_destroy);
    RUN_TEST(test_api_rpc_e2e_r19_server_reliable_response_ack_blackout_times_out);
    RUN_TEST(test_api_rpc_e2e_r20_server_reliable_response_late_ack_does_not_resurrect);
    RUN_TEST(test_api_rpc_e2e_r21_server_reliable_response_stream_two_messages);
    RUN_TEST(test_api_rpc_e2e_r22_response_count_invalid_future_returns_zero);
    RUN_TEST(test_api_rpc_e2e_r23_respond_reliable_argument_validation);
    RUN_TEST(test_api_rpc_e2e_r24_respond_reliable_allocation_failures);
    RUN_TEST(test_api_rpc_e2e_r25_respond_reliable_tag_exhaustion_returns_null);
    RUN_TEST(test_api_rpc_e2e_r26_respond_reliable_retransmit_media_error_notifies_then_times_out);
    RUN_TEST(test_api_rpc_e2e_r27_respond_reliable_lag_paths);
    RUN_TEST(test_api_rpc_e2e_r28_request_introspection_and_borrow_contract);
    RUN_TEST(test_api_rpc_e2e_r36_response_header_layout_and_seqno_exhaustion);
    RUN_TEST(test_api_rpc_e2e_r37_reserved_bits_are_ignored);
    RUN_TEST(test_api_rpc_e2e_r38_response_log_timeout);
    RUN_TEST(test_rpc_on_pinned_topic);
    return UNITY_END();
}
