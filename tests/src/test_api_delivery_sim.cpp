// Several nodes exchange messages, requests, and streams of responses over a simulated network in simulated time. The
// guarantees of the session layer are checked against a record of everything that has been sent:
//
// - No subscriber receives the same message twice. Ordered subscribers receive them in the order of publication.
// - A message that arrives while its publisher is still waiting for the outcome is delivered.
// - If the publisher is told that the message is delivered, it is delivered.
// - A node that has accepted a message does not reject it while its publisher is still waiting for the outcome.
// - The lack of memory is only reported if there is any.
// - The same applies to responses. In addition, the server is only told to stop if the client is gone, and never for a
//   response that the client has accepted.
//
// The longest transit time that the nodes are configured for is short and different on each of them, otherwise the
// states would live so long that their expiration would not be tested.
//
// The numbers of the first and the last random test case can be given as arguments, which is useful for long campaigns.

#include <cy_platform.h>
#include <unity.h>
#include "delivery_sim_config.h"
#include "guarded_heap.h"
#include "message.h"
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <functional>
#include <iostream>
#include <map>
#include <memory>
#include <queue>
#include <random>
#include <set>
#include <string>
#include <tuple>
#include <vector>

std::int64_t delivery_sim_transit_max_us = 0; // NOLINT(*-non-const-global-variables)

namespace {
constexpr cy_us_t     second       = 1'000'000;
constexpr cy_us_t     hour         = 3600 * second;
constexpr std::size_t header_bytes = 24U;
constexpr std::size_t node_count   = 3U; ///< The first one publishes more than others.
constexpr cy_us_t     max_window   = 2 * second;

constexpr std::uint8_t header_msg_be   = 0U;
constexpr std::uint8_t header_msg_rel  = 1U;
constexpr std::uint8_t header_msg_ack  = 2U;
constexpr std::uint8_t header_msg_nack = 3U;
constexpr std::uint8_t header_rsp_rel  = 5U;
constexpr std::uint8_t header_rsp_ack  = 6U;
constexpr std::uint8_t header_rsp_nack = 7U;

struct simulator_t;

struct subscriber_t
{
    std::size_t  node    = 0U;
    bool         ordered = false;
    std::string  name{};
    cy_future_t* future = nullptr;

    std::set<std::size_t>                                          received{};
    std::map<std::size_t, cy_us_t>                                 held{}; ///< Arrived but not received, if ordered.
    std::map<std::pair<std::uint64_t, std::string>, std::uint64_t> last{}; ///< By the session and the topic.

    [[nodiscard]] bool matches(const std::string& topic) const { return (name == topic) || name.ends_with('>'); }
};

/// The index of the message in the record is its payload.
struct record_t
{
    std::size_t           node    = 0U;
    std::uint64_t         session = 0U; ///< Changes when the publisher restarts.
    std::string           topic{};
    bool                  reliable = false;
    bool                  waiting  = true; ///< The publisher waits for the outcome.
    bool                  success  = false;
    bool                  failure  = false;
    std::set<std::size_t> excused{}; ///< Nodes where an ordered subscriber was destroyed while it could be holding it.
    bool                  request = false;
    bool                  open    = false; ///< The client is waiting for the responses.
    std::set<std::size_t> required{};      ///< The nodes that must deliver the message.
    std::set<std::size_t> delivered{};     ///< The nodes that have done so.
    std::set<std::uint64_t> accepted{};    ///< The sessions of the nodes that have acknowledged the message.
};

/// The index of the response in the record is its payload.
struct response_t
{
    std::size_t request  = 0U; ///< The index of the message.
    bool        reliable = false;
    bool        required = false;
    bool        received = false;
    bool        success  = false;
    bool        nack     = false;
};

struct stream_t
{
    cy_breadcrumb_t breadcrumb{};
    std::size_t     request  = 0U;
    std::size_t     count    = 0U; ///< The number of remaining responses.
    cy_us_t         period   = 0;
    cy_us_t         timeout  = 0;
    double          reliable = 0; ///< The probability.
    cy_us_t         next     = 0;
};

struct frame_t
{
    cy_us_t                    at          = 0;
    cy_us_t                    sent        = 0; ///< When it leaves the transmission queue.
    std::uint64_t              order       = 0U;
    std::size_t                source      = 0U;
    std::size_t                destination = 0U;
    bool                       unicast     = false;
    std::uint32_t              subject_id  = 0U;
    cy_prio_t                  priority    = cy_prio_nominal;
    std::vector<unsigned char> data{};

    bool operator<(const frame_t& other) const { return std::tie(at, order) > std::tie(other.at, other.order); }
};

struct node_t : cy_platform_t
{
    simulator_t*                             sim   = nullptr;
    std::size_t                              index = 0U;
    guarded_heap_t                           heap{};
    cy_us_t                                  transit_max  = 0;
    cy_us_t                                  offset       = 0;     ///< Of the clock.
    double                                   rate         = 1;     ///< Of the clock.
    double                                   oom          = 0;     ///< The probability of an allocation failure.
    bool                                     scarce       = false; ///< True if allocations may fail.
    std::uint64_t                            session      = 0U;
    cy_us_t                                  restarted_at = -hour;
    std::set<std::uint32_t>                  readers{};
    std::vector<subscriber_t*>               subscribers{};
    std::map<std::string, cy_publisher_t*>   publishers{};
    std::map<cy_future_t*, std::size_t>      pending{};
    std::map<cy_future_t*, std::size_t>      requests{};
    std::map<cy_future_t*, std::size_t>      responses{}; ///< Those that are not acknowledged yet.
    std::vector<stream_t>                    streams{};
    std::vector<std::pair<cy_us_t, cy_us_t>> outages{};
};

struct simulator_t
{
    std::mt19937_64                      rng{};
    cy_us_t                              now      = 0;
    std::uint64_t                        order    = 0U;
    std::uint64_t                        sessions = 0U;
    std::function<bool(const frame_t&)>  drop{}; ///< If set, replaces the random losses.
    std::function<bool(const frame_t&)>  hold{}; ///< The first frame that matches is kept until release().
    frame_t                              held{};
    double                               loss        = 0;
    double                               ack_loss    = 0;
    double                               stuck       = 0;
    double                               slow        = 0;
    cy_us_t                              transit_max = 0;
    std::vector<std::unique_ptr<node_t>> nodes{};
    std::priority_queue<frame_t>         network{};
    std::deque<record_t>                 records{};
    /// The reliable messages by the publisher, the topic hash, and the tag.
    std::map<std::pair<std::size_t, std::string>, std::size_t> tags{};
    std::deque<response_t>                                     responses{};
    std::function<stream_t()>          respond{}; ///< If set, invoked for every request to choose the parameters.
    std::function<void(subscriber_t&)> react{};   ///< If set, invoked at the end of the callback of the subscriber.
    std::deque<subscriber_t>           subscribers{};
    std::string                        name{};
    std::string                        failure{};

    double  uniform() { return static_cast<double>(rng() >> 11U) * 0x1p-53; }
    bool    chance(const double p) { return uniform() < p; }
    double  log_uniform(const double lo, const double hi) { return lo * std::pow(hi / lo, uniform()); }
    cy_us_t random_time(const double lo, const double hi) { return static_cast<cy_us_t>(log_uniform(lo, hi) * 1e6); }
    void    fail(const std::string& what)
    {
        failure += failure.empty() ? (what + " at " + std::to_string(static_cast<double>(now) * 1e-6)) : "";
    }
};

node_t& node_from(cy_platform_t* const platform) { return *static_cast<node_t*>(platform); }

/// To be invoked before any use of the library.
node_t& enter(node_t& self)
{
    delivery_sim_transit_max_us = self.transit_max;
    return self;
}

cy_us_t local_time(const node_t& self, const cy_us_t at)
{
    return self.offset + static_cast<cy_us_t>(static_cast<double>(at) * self.rate);
}

bool is_connected(const node_t& self)
{
    return std::ranges::none_of(
      self.outages, [&](const auto& x) { return (self.sim->now >= x.first) && (self.sim->now < x.second); });
}

// =====================================================================================================================

/// The accepted messages are those that have been acknowledged because ordered subscribers may still be holding them.
void check_replies(const node_t& self, const std::size_t destination, const frame_t& frame)
{
    const auto        type = frame.data.at(0);
    const std::string tag(frame.data.begin() + 8, frame.data.begin() + header_bytes);
    if (type == header_msg_rel) {
        std::uint64_t payload = 0U;
        std::memcpy(&payload, &frame.data.at(header_bytes), sizeof(payload));
        self.sim->tags[{ self.index, tag }] = static_cast<std::size_t>(payload);
    }
    if ((type == header_msg_ack) || (type == header_msg_nack)) {
        const std::size_t id  = self.sim->tags.at({ destination, tag });
        record_t&         rec = self.sim->records.at(id);
        if (type == header_msg_ack) {
            rec.accepted.insert(self.session);
        } else if (rec.waiting && rec.accepted.contains(self.session)) {
            self.sim->fail("accepted message " + std::to_string(id) + " rejected");
        }
    }
}

void transmit(node_t& self, const std::size_t destination, frame_t frame, const cy_us_t deadline)
{
    check_replies(self, destination, frame);
    simulator_t& sim  = *self.sim;
    frame.source      = self.index;
    frame.destination = destination;
    const auto type   = frame.data.at(0);
    const bool ack    = (type == header_msg_ack) || (type == header_msg_nack) || //
                     (type == header_rsp_ack) || (type == header_rsp_nack);
    const auto loss = ack ? sim.ack_loss : sim.loss;
    if (sim.hold && sim.hold(frame)) {
        sim.held = std::move(frame);
        sim.hold = {};
        return;
    }
    if (is_connected(self) && !(sim.drop ? sim.drop(frame) : sim.chance(loss))) {
        frame.sent = sim.now;
        // Some of the frames are stuck in the transmission queue, but not longer than allowed, or in the network.
        if (sim.chance(sim.stuck)) {
            const cy_us_t budget = std::clamp<cy_us_t>(deadline - local_time(self, sim.now), 0, 20 * second);
            frame.sent += static_cast<cy_us_t>(sim.uniform() * static_cast<double>(budget));
        }
        frame.at = frame.sent + 1000;
        if (sim.chance(sim.slow)) {
            frame.at += static_cast<cy_us_t>(sim.uniform() * static_cast<double>(sim.transit_max));
        }
        frame.order = sim.order++;
        sim.network.push(std::move(frame));
    }
}

void release(simulator_t& sim)
{
    sim.held.at = sim.now;
    sim.network.push(std::move(sim.held));
}

std::vector<unsigned char> flatten(const cy_bytes_t message)
{
    std::vector<unsigned char> out{};
    for (const cy_bytes_t* p = &message; p != nullptr; p = p->next) {
        const auto* const data = static_cast<const unsigned char*>(p->data);
        out.insert(out.end(), data, data + p->size);
    }
    return out;
}

extern "C" cy_subject_writer_t* v_writer_new(cy_platform_t* const, const std::uint32_t)
{
    return new cy_subject_writer_t{};
}
extern "C" void v_writer_destroy(cy_platform_t* const, cy_subject_writer_t* const writer) { delete writer; }

extern "C" cy_err_t v_writer_send(cy_platform_t* const       platform,
                                  cy_subject_writer_t* const writer,
                                  const cy_us_t              deadline,
                                  const cy_prio_t            priority,
                                  const cy_bytes_t           message)
{
    node_t& self = node_from(platform);
    for (std::size_t i = 0U; i < self.sim->nodes.size(); i++) {
        if (i != self.index) {
            frame_t frame{};
            frame.subject_id = writer->subject_id;
            frame.priority   = priority;
            frame.data       = flatten(message);
            transmit(self, i, std::move(frame), deadline);
        }
    }
    return CY_OK;
}

extern "C" cy_subject_reader_t* v_reader_new(cy_platform_t* const platform,
                                             const std::uint32_t  subject_id,
                                             const std::size_t    extent)
{
    TEST_ASSERT_TRUE(node_from(platform).readers.insert(subject_id).second);
    return new cy_subject_reader_t{ .subject_id = subject_id, .extent = extent };
}
extern "C" void v_reader_destroy(cy_platform_t* const platform, cy_subject_reader_t* const reader)
{
    TEST_ASSERT_EQUAL_size_t(1U, node_from(platform).readers.erase(reader->subject_id));
    delete reader;
}
extern "C" void v_reader_extent_set(cy_platform_t* const, cy_subject_reader_t* const, const std::size_t) {}

extern "C" cy_err_t v_unicast(cy_platform_t* const   platform,
                              const cy_lane_t* const lane,
                              const cy_us_t          deadline,
                              const cy_bytes_t       message)
{
    frame_t frame{};
    frame.unicast  = true;
    frame.priority = lane->prio;
    frame.data     = flatten(message);
    transmit(node_from(platform), static_cast<std::size_t>(lane->id - 1U), std::move(frame), deadline);
    return CY_OK;
}
extern "C" void     v_unicast_extent_set(cy_platform_t* const, const std::size_t) {}
extern "C" cy_err_t v_spin(cy_platform_t* const, const cy_us_t) { return CY_OK; }
extern "C" cy_us_t  v_now(cy_platform_t* const platform)
{
    const node_t& self = node_from(platform);
    return local_time(self, self.sim->now);
}

extern "C" void* v_realloc(cy_platform_t* const platform, void* const ptr, const std::size_t size)
{
    node_t& self = node_from(platform);
    return ((size > 0U) && self.sim->chance(self.oom)) ? nullptr : guarded_heap_realloc(&self.heap, ptr, size);
}

/// The initial tags of the first sessions are often close to the wraparound. This is not done later because then they
/// would also be close to those of the previous sessions, which is practically impossible otherwise.
extern "C" std::uint64_t v_random(cy_platform_t* const platform)
{
    const node_t& self = node_from(platform);
    const bool    wrap = (self.session < node_count) && (self.sim->now < second) && self.sim->chance(0.5);
    return wrap ? (UINT64_MAX - (self.sim->rng() % 1000U)) : self.sim->rng();
}

constexpr cy_platform_vtable_t platform_vtable = { .subject_writer_new        = v_writer_new,
                                                   .subject_writer_destroy    = v_writer_destroy,
                                                   .subject_writer_send       = v_writer_send,
                                                   .subject_reader_new        = v_reader_new,
                                                   .subject_reader_destroy    = v_reader_destroy,
                                                   .subject_reader_extent_set = v_reader_extent_set,
                                                   .unicast                   = v_unicast,
                                                   .unicast_extent_set        = v_unicast_extent_set,
                                                   .spin                      = v_spin,
                                                   .now                       = v_now,
                                                   .realloc                   = v_realloc,
                                                   .random                    = v_random };

// =====================================================================================================================

/// Only the interactions with the network are supposed to fail due to the lack of memory.
struct no_oom_t
{
    explicit no_oom_t(node_t& x)
      : node(x)
      , oom(x.oom)
    {
        x.oom = 0;
    }
    ~no_oom_t() { node.oom = oom; }
    no_oom_t(const no_oom_t&)            = delete;
    no_oom_t(no_oom_t&&)                 = delete;
    no_oom_t& operator=(const no_oom_t&) = delete;
    no_oom_t& operator=(no_oom_t&&)      = delete;

    node_t& node;
    double  oom;
};

std::size_t payload_id(const cy_message_t* const message)
{
    std::uint64_t out = 0U;
    TEST_ASSERT_EQUAL_size_t(sizeof(out), cy_message_read(message, 0U, sizeof(out), &out));
    return static_cast<std::size_t>(out);
}

extern "C" void on_arrival(cy_future_t* const future)
{
    auto&              self    = *static_cast<subscriber_t*>(cy_future_context(future).ptr[0]);
    simulator_t&       sim     = *static_cast<simulator_t*>(cy_future_context(future).ptr[1]);
    node_t&            node    = *sim.nodes.at(self.node);
    const cy_arrival_t arrival = cy_arrival_move(future);
    if (arrival.message.content == nullptr) {
        if ((cy_future_error(future) != CY_ERR_MEMORY) || !node.scarce) {
            sim.fail("false error");
        }
    } else {
        const std::size_t id = payload_id(arrival.message.content);
        cy_message_refcount_dec(arrival.message.content);
        record_t& rec = sim.records.at(id);
        // If there are several subscribers on the node, only one of them can respond.
        if (rec.delivered.insert(self.node).second && rec.request && sim.respond) {
            stream_t stream   = sim.respond();
            stream.breadcrumb = arrival.breadcrumb;
            stream.request    = id;
            stream.next       = sim.now;
            node.streams.push_back(stream);
        }
        self.held.erase(id);
        if (!self.received.insert(id).second) {
            sim.fail("message " + std::to_string(id) + " repeated");
        }
        if (self.ordered) {
            std::uint64_t& last = self.last[{ rec.session, rec.topic }]; // The number of the last message plus one.
            if (id < last) {
                sim.fail("message " + std::to_string(id) + " after " + std::to_string(last - 1U));
            }
            last = id + 1U;
        }
        if (sim.react) {
            sim.react(self);
        }
    }
}

void retire_future(node_t& self, cy_future_t* const future)
{
    self.sim->records.at(self.pending.at(future)).waiting = false;
    self.pending.erase(future);
    cy_future_destroy(future);
}

extern "C" void on_published(cy_future_t* const future)
{
    if (cy_future_done(future)) {
        node_t&   self = *static_cast<node_t*>(cy_future_context(future).ptr[0]);
        record_t& rec  = self.sim->records.at(self.pending.at(future));
        rec.success    = cy_future_error(future) == CY_OK;
        rec.failure    = !rec.success;
        retire_future(self, future);
    }
}

extern "C" void on_response(cy_future_t* const future)
{
    const cy_response_t response = cy_response_move(future);
    if (response.message.content != nullptr) { // Otherwise, it is a timeout.
        const node_t&     self = *static_cast<node_t*>(cy_future_context(future).ptr[0]);
        const std::size_t id   = payload_id(response.message.content);
        cy_message_refcount_dec(response.message.content);
        response_t& rec = self.sim->responses.at(id);
        if (rec.received || (rec.request != self.requests.at(future))) {
            self.sim->fail("response " + std::to_string(id) + " repeated or misdelivered");
        }
        rec.received = true;
    }
}

extern "C" void on_responded(cy_future_t* const future)
{
    if (cy_future_done(future)) {
        node_t&     self          = *static_cast<node_t*>(cy_future_context(future).ptr[0]);
        response_t& rec           = self.sim->responses.at(self.responses.at(future));
        rec.success               = cy_future_error(future) == CY_OK;
        rec.nack                  = cy_future_error(future) == CY_ERR_NACK;
        const record_t& req       = self.sim->records.at(rec.request);
        const bool      restarted = self.sim->nodes.at(req.node)->session != req.session;
        if (rec.nack && !restarted && (rec.received || req.open)) {
            self.sim->fail("response " + std::to_string(self.responses.at(future)) + " mistakenly rejected");
        }
        self.responses.erase(future);
        cy_future_destroy(future);
    }
}

void serve(node_t& self)
{
    const no_oom_t guard(enter(self));
    for (stream_t& x : self.streams) {
        for (; (x.count > 0U) && (x.next <= self.sim->now); x.next += x.period) {
            x.count--;
            response_t rec{};
            rec.request                 = x.request;
            rec.reliable                = self.sim->chance(x.reliable);
            const std::uint64_t payload = self.sim->responses.size();
            const cy_bytes_t    message = { .size = sizeof(payload), .data = &payload, .next = nullptr };
            self.sim->responses.push_back(rec);
            if (rec.reliable) {
                cy_future_t* const future = cy_respond_reliable(&x.breadcrumb, cy_now(self.cy) + x.timeout, message);
                TEST_ASSERT_NOT_NULL(future);
                self.responses[future] = static_cast<std::size_t>(payload);
                cy_future_context_set(future, cy_user_context_t{ { &self } });
                cy_future_callback_set(future, on_responded);
            } else {
                TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_respond(&x.breadcrumb, cy_now(self.cy) + second, message));
            }
        }
    }
    std::erase_if(self.streams, [](const stream_t& x) { return x.count == 0U; });
}

void close_request(node_t& self, cy_future_t* const future)
{
    enter(self);
    self.sim->records.at(self.requests.at(future)).open = false;
    self.requests.erase(future);
    cy_future_destroy(future);
}

void start(node_t& self)
{
    const no_oom_t guard(enter(self));
    self.session = self.sim->sessions++;
    TEST_ASSERT_NOT_NULL(cy_new(&self, cy_str(("n" + std::to_string(self.index)).c_str()), cy_str("")));
    TEST_ASSERT_NOT_NULL(self.cy);
}

/// The window is negative if the subscriber is not ordered.
subscriber_t& subscribe(node_t& self, const char* const name, const cy_us_t window)
{
    self.sim->subscribers.push_back({});
    subscriber_t&  sub = self.sim->subscribers.back();
    const no_oom_t guard(enter(self));
    sub.node    = self.index;
    sub.ordered = window >= 0;
    sub.name    = name;
    sub.future =
      sub.ordered ? cy_subscribe_ordered(self.cy, cy_str(name), 64U, window) : cy_subscribe(self.cy, cy_str(name), 64U);
    TEST_ASSERT_NOT_NULL(sub.future);
    cy_future_context_set(sub.future, cy_user_context_t{ { &sub, self.sim } });
    cy_future_callback_set(sub.future, on_arrival);
    self.subscribers.push_back(&sub);
    return sub;
}

void unsubscribe(node_t& self, const std::size_t index)
{
    enter(self);
    const subscriber_t& sub = *self.subscribers.at(index);
    cy_future_destroy(sub.future);
    for (const auto& [id, at] : sub.held) {
        if ((self.sim->now - at) < (max_window * 2)) {
            self.sim->records.at(id).excused.insert(self.index);
        }
    }
    self.subscribers.erase(self.subscribers.begin() + static_cast<std::ptrdiff_t>(index));
}

void stop(node_t& self)
{
    enter(self);
    while (!self.subscribers.empty()) {
        unsubscribe(self, 0U);
    }
    while (!self.pending.empty()) {
        retire_future(self, self.pending.begin()->first);
    }
    while (!self.requests.empty()) {
        close_request(self, self.requests.begin()->first);
    }
    for (const auto& [future, id] : self.responses) {
        cy_future_destroy(future);
    }
    self.responses.clear();
    self.streams.clear();
    for (const auto& [topic, publisher] : self.publishers) {
        cy_unadvertise(publisher);
    }
    self.publishers.clear();
    cy_destroy(self.cy);
    TEST_ASSERT_NULL(self.cy);
    TEST_ASSERT_TRUE(self.readers.empty());
    TEST_ASSERT_EQUAL_size_t(0U, guarded_heap_allocated_fragments(&self.heap));
}

cy_publisher_t* advertise(node_t& self, const std::string& topic)
{
    const no_oom_t   guard(enter(self));
    cy_publisher_t*& publisher = self.publishers[topic];
    if (publisher == nullptr) {
        publisher = cy_advertise(self.cy, cy_str(topic.c_str()));
        TEST_ASSERT_NOT_NULL(publisher);
    }
    return publisher;
}

std::size_t publish(node_t& self, const std::string& topic, const bool reliable, const cy_us_t timeout)
{
    cy_publisher_t* const publisher = advertise(self, topic);
    const no_oom_t        guard(enter(self));
    const std::size_t     id = self.sim->records.size();
    record_t              rec{};
    rec.node     = self.index;
    rec.session  = self.session;
    rec.topic    = topic;
    rec.reliable = reliable;
    self.sim->records.push_back(rec);
    const std::uint64_t payload = id;
    const cy_bytes_t    message = { .size = sizeof(payload), .data = &payload, .next = nullptr };
    if (reliable) {
        cy_future_t* const future = cy_publish_reliable(publisher, cy_now(self.cy) + timeout, message);
        TEST_ASSERT_NOT_NULL(future);
        self.pending[future] = id;
        cy_future_context_set(future, cy_user_context_t{ { &self } });
        cy_future_callback_set(future, on_published);
    } else {
        TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_publish(publisher, cy_now(self.cy) + timeout, message));
    }
    return id;
}

/// Best-effort if there is no timeout.
std::size_t publish(node_t& self, const std::string& topic, const cy_us_t timeout = 0)
{
    return publish(self, topic, timeout > 0, (timeout > 0) ? timeout : second);
}

/// The responses are accepted until close_request().
void request(node_t& self, const std::string& topic, const cy_us_t timeout)
{
    cy_publisher_t* const publisher = advertise(self, topic);
    const no_oom_t        guard(enter(self));
    const std::size_t     id = self.sim->records.size();
    record_t              rec{};
    rec.node    = self.index;
    rec.session = self.session;
    rec.topic   = topic;
    rec.waiting = false; // The outcome is not known.
    rec.request = true;
    rec.open    = true;
    self.sim->records.push_back(rec);
    const std::uint64_t payload = id;
    const cy_bytes_t    message = { .size = sizeof(payload), .data = &payload, .next = nullptr };
    cy_future_t* const  future  = cy_request(publisher, cy_now(self.cy) + timeout, second, message);
    TEST_ASSERT_NOT_NULL(future);
    self.requests[future] = id;
    cy_future_context_set(future, cy_user_context_t{ { &self } });
    cy_future_callback_set(future, on_response);
}

void receive(node_t& self, const frame_t& frame)
{
    if (!is_connected(self) || (!frame.unicast && !self.readers.contains(frame.subject_id))) {
        return;
    }
    enter(self);
    if (frame.data.at(0) == header_msg_rel) {
        std::uint64_t payload = 0U;
        std::uint64_t hash    = 0U;
        std::memcpy(&payload, &frame.data.at(header_bytes), sizeof(payload));
        for (std::size_t i = 0U; i < sizeof(hash); i++) {
            hash |= std::uint64_t{ frame.data.at(8U + i) } << (i * 8U);
        }
        const auto id = static_cast<std::size_t>(payload);
        // Ordered subscribers can refuse late messages. Pattern subscribers may not know the topic yet.
        record_t&  rec      = self.sim->records.at(id);
        const bool known    = cy_topic_find_by_hash(self.cy, hash) != nullptr;
        const bool accepted = std::ranges::any_of(self.subscribers, [&](const subscriber_t* const x) {
            return !x->ordered && x->matches(rec.topic) && (known || !x->name.ends_with('>'));
        });
        if (rec.waiting && accepted && (self.oom <= 0)) {
            rec.required.insert(self.index);
        }
        for (subscriber_t* const x : self.subscribers) {
            if (x->ordered && x->matches(rec.topic)) {
                x->held.insert_or_assign(id, self.sim->now);
            }
        }
    }
    if (frame.data.at(0) == header_rsp_rel) {
        std::uint64_t payload = 0U;
        std::memcpy(&payload, &frame.data.at(header_bytes), sizeof(payload));
        response_t& rec = self.sim->responses.at(static_cast<std::size_t>(payload));
        rec.required    = rec.required || (self.sim->records.at(rec.request).open && (self.oom <= 0));
    }
    cy_message_t* const message = cy_test_message_make(&self.heap, frame.data.data(), frame.data.size());
    TEST_ASSERT_NOT_NULL(message);
    cy_on_message(&self,
                  cy_lane_t{ .id = frame.source + 1U, .ctx = {}, .prio = frame.priority },
                  frame.unicast ? nullptr : &frame.subject_id,
                  cy_message_ts_t{ .timestamp = cy_now(self.cy), .content = message });
}

/// Whatever is in the transmission queue is lost. The messages that are already in transit are not, unless the
/// subscribers may have forgotten the session: they remember only one previous session, and only if there is enough
/// memory.
void restart(node_t& self)
{
    constexpr cy_us_t lifetime = 600 * second; // Of the state of a session at the subscribers, given the deadlines.
    stop(self);
    const bool in_transit = ((self.sim->now - self.restarted_at) > lifetime) &&
                            std::ranges::none_of(self.sim->nodes, [](const auto& x) { return x->scarce; });
    std::priority_queue<frame_t> remaining{};
    for (; !self.sim->network.empty(); self.sim->network.pop()) {
        const frame_t& frame = self.sim->network.top();
        const bool     keep  = (frame.source != self.index) || (in_transit && (frame.sent <= self.sim->now));
        if (keep && (frame.destination != self.index)) {
            remaining.push(frame);
        }
    }
    self.sim->network = std::move(remaining);
    self.restarted_at = self.sim->now;
    start(self);
}

node_t& add_node(simulator_t& sim, const cy_us_t transit_max)
{
    sim.nodes.push_back(std::make_unique<node_t>());
    node_t& node = *sim.nodes.back();
    guarded_heap_init(&node.heap, sim.rng());
    node.subject_id_modulus = CY_SUBJECT_ID_MODULUS_16bit;
    node.vtable             = &platform_vtable;
    node.sim                = &sim;
    node.index              = sim.nodes.size() - 1U;
    node.transit_max        = transit_max;
    node.offset             = static_cast<cy_us_t>(sim.uniform() * 1e9);
    start(node);
    return node;
}

void spin(simulator_t& sim, const cy_us_t step)
{
    sim.now += step;
    while (!sim.network.empty() && (sim.network.top().at <= sim.now)) {
        const frame_t frame = sim.network.top();
        sim.network.pop();
        receive(*sim.nodes.at(frame.destination), frame);
    }
    for (const auto& node : sim.nodes) {
        enter(*node);
        TEST_ASSERT_EQUAL_UINT8(CY_OK, cy_spin_until(node->cy, 0));
        serve(*node);
    }
}

void spin_for(simulator_t& sim, const cy_us_t duration, const cy_us_t step = 50'000)
{
    for (const cy_us_t end = sim.now + duration; sim.now < end;) {
        spin(sim, step);
    }
}

/// Checks the guarantees.
void finalize(simulator_t& sim)
{
    for (const auto& node : sim.nodes) {
        stop(*node);
    }
    sim.network = {};
    TEST_ASSERT_EQUAL_size_t(0U, cy_test_message_live_count());
    for (std::size_t id = 0U; id < sim.records.size(); id++) {
        const record_t& rec = sim.records.at(id);
        if (rec.success && rec.delivered.empty() && rec.excused.empty()) {
            sim.fail("message " + std::to_string(id) + " reported as delivered but it is not");
        }
        if (!std::ranges::all_of(rec.required, [&](const std::size_t x) {
                return rec.delivered.contains(x) || rec.excused.contains(x);
            })) {
            sim.fail("message " + std::to_string(id) + " lost");
        }
    }
    for (std::size_t id = 0U; id < sim.responses.size(); id++) {
        const response_t& rec = sim.responses.at(id);
        if ((rec.success || rec.required) && !rec.received) {
            sim.fail("response " + std::to_string(id) + (rec.success ? " falsely acknowledged" : " lost"));
        }
    }
    TEST_ASSERT_MESSAGE(sim.failure.empty(), (sim.name + sim.failure).c_str());
}

// =====================================================================================================================

struct totals_t
{
    std::size_t published = 0U;
    std::size_t reliable  = 0U;
    std::size_t delivered = 0U;
    std::size_t failed    = 0U;
    std::size_t requests  = 0U;
    std::size_t responses = 0U;
    std::size_t received  = 0U;
    std::size_t rejected  = 0U;
};

void random_subscribe(node_t& self)
{
    simulator_t&      sim     = *self.sim;
    const bool        ordered = sim.chance(0.4);
    const char* const name    = sim.chance(0.3) ? "/t/>" : (sim.chance(0.5) ? "/t/a" : "/t/b");
    subscribe(self, name, ordered ? static_cast<cy_us_t>(sim.uniform() * static_cast<double>(max_window)) : -1);
}

void random_change_subscribers(node_t& self)
{
    simulator_t&      sim   = *self.sim;
    const std::size_t count = self.subscribers.size();
    if ((count > 2U) || ((count > 0U) && sim.chance(0.4))) {
        unsubscribe(self, static_cast<std::size_t>(sim.rng() % count));
    } else {
        random_subscribe(self);
    }
}

void random_advertise(node_t& self, const std::string& topic)
{
    simulator_t& sim = *self.sim;
    if (!self.publishers.contains(topic) && sim.chance(0.5)) {
        cy_ack_timeout_set(advertise(self, topic), sim.random_time(0.05, 2), sim.random_time(0.5, 1000));
    }
}

void random_publish(node_t& self, const bool reliable, const double max_timeout)
{
    simulator_t&      sim   = *self.sim;
    const std::string topic = sim.chance(0.7) ? "/t/a" : "/t/b";
    random_advertise(self, topic);
    publish(self, topic, reliable, sim.random_time(0.05, max_timeout));
}

void random_case(const std::uint64_t seed, totals_t& totals)
{
    simulator_t sim{};
    sim.name = "seed " + std::to_string(seed) + ": ";
    sim.rng.seed(seed);
    const auto   duration     = sim.random_time(100, 1500);
    const double max_timeout  = sim.log_uniform(1, 300);
    const double rate         = sim.log_uniform(0.05, 3);
    const double reliable     = sim.uniform();
    const bool   oom          = sim.chance(0.3);
    const double request_rate = sim.chance(0.5) ? 0 : sim.log_uniform(0.001, 0.03);
    sim.loss                  = sim.chance(0.3) ? 0 : (sim.uniform() * 0.5);
    sim.ack_loss              = sim.chance(0.3) ? 0 : (sim.uniform() * 0.7);
    sim.stuck                 = 0.05;
    sim.slow                  = 0.2;
    sim.transit_max           = INT64_MAX;
    for (std::size_t i = 0U; i < node_count; i++) {
        node_t& node    = add_node(sim, sim.random_time(1.5, 30));
        node.rate       = 1 + ((sim.uniform() - 0.5) * 1e-4);
        node.oom        = (oom && (i > 0U)) ? (sim.uniform() * 0.3) : 0;
        node.scarce     = node.oom > 0;
        sim.transit_max = std::min(sim.transit_max, (node.transit_max * 9) / 10); // The clocks are not exact.
        for (cy_us_t at = 0; (at < duration) && sim.chance(0.8);) {
            const cy_us_t from = at + sim.random_time(5, 400);
            at                 = from + sim.random_time(1, 300);
            node.outages.emplace_back(from, at);
        }
    }
    sim.respond = [&] {
        return stream_t{ .count    = sim.chance(0.5) ? 1U : static_cast<std::size_t>(sim.log_uniform(1, 1000)),
                         .period   = sim.random_time(0.01, 5),
                         .timeout  = sim.random_time(0.05, max_timeout),
                         .reliable = sim.chance(0.5) ? 1 : sim.uniform() };
    };
    node_t& first = *sim.nodes.front();
    random_subscribe(*sim.nodes.at(1U));
    random_subscribe(*sim.nodes.at(2U));

    sim.react = [&](const subscriber_t& sub) {
        node_t& node = *sim.nodes.at(sub.node);
        if (sim.chance(0.003)) {
            unsubscribe(node,
                        static_cast<std::size_t>(std::ranges::find(node.subscribers, &sub) - node.subscribers.begin()));
        }
        if (sim.chance(0.003)) {
            random_subscribe(node);
        }
        if (sim.chance(0.003)) {
            random_publish(node, sim.chance(0.5), max_timeout);
        }
    };

    constexpr cy_us_t step = 50'000;
    for (cy_us_t next = 0; sim.now < duration;) {
        spin(sim, step);
        if (sim.now >= next) {
            next         = sim.now + static_cast<cy_us_t>((-std::log(1 - sim.uniform()) / rate) * 1e6);
            node_t& node = *sim.nodes.at(sim.chance(0.8) ? 0U : 1U);
            if (sim.chance(0.01)) { // A burst; mostly best-effort messages, which are not limited by the memory.
                const auto   count = static_cast<std::size_t>(sim.log_uniform(100, 1500));
                const double p     = sim.chance(0.3) ? 0.5 : 0;
                for (std::size_t i = 0U; i < count; i++) {
                    random_publish(node, sim.chance(p), max_timeout);
                }
            } else {
                random_publish(node, sim.chance(reliable), max_timeout);
            }
        }
        if (sim.chance(request_rate)) {
            random_advertise(first, "/t/a");
            request(first, "/t/a", sim.random_time(0.05, max_timeout));
        }
        if (sim.chance(request_rate) && !first.requests.empty()) {
            close_request(
              first,
              std::next(first.requests.begin(), static_cast<std::ptrdiff_t>(sim.rng() % first.requests.size()))->first);
        }
        if (sim.chance(0.001) && !first.pending.empty()) {
            enter(first);
            retire_future(first, first.pending.begin()->first);
        }
        if (sim.chance(0.0003)) {
            random_change_subscribers(*sim.nodes.at(sim.chance(0.5) ? 1U : 2U));
        }
        if (sim.chance(0.0002)) {
            restart(first);
        }
        if (sim.chance(0.0002)) {
            node_t& node = *sim.nodes.at(sim.chance(0.5) ? 1U : 2U);
            restart(node);
            random_subscribe(node);
        }
    }
    const auto is_busy = [](const std::unique_ptr<node_t>& x) { return !x->pending.empty() || !x->responses.empty(); };
    for (const auto& node : sim.nodes) {
        node->streams.clear();
    }
    sim.react = {};
    while (!sim.network.empty() || std::ranges::any_of(sim.nodes, is_busy)) {
        spin(sim, step);
    }
    for (const record_t& rec : sim.records) {
        totals.published++;
        totals.reliable += rec.reliable ? 1U : 0U;
        totals.delivered += rec.success ? 1U : 0U;
        totals.failed += rec.failure ? 1U : 0U;
        totals.requests += rec.request ? 1U : 0U;
    }
    for (const response_t& rec : sim.responses) {
        totals.responses++;
        totals.received += rec.received ? 1U : 0U;
        totals.rejected += rec.nack ? 1U : 0U;
    }
    finalize(sim);
}

std::array<std::uint64_t, 2>& seeds()
{
    static std::array<std::uint64_t, 2> out = { 1U, 60U };
    return out;
}

void test_api_delivery_sim_random()
{
    totals_t totals{};
    for (std::uint64_t seed = seeds().front(); seed <= seeds().back(); seed++) {
        random_case(seed, totals);
    }
    std::cout << "published " << totals.published << ", reliable " << totals.reliable << ", delivered "
              << totals.delivered << ", failed " << totals.failed << ", requests " << totals.requests << ", responses "
              << totals.responses << ", received " << totals.received << ", rejected " << totals.rejected << "\n";
    if (seeds().back() > (seeds().front() + 10U)) { // The individual cases do not cover everything.
        TEST_ASSERT_TRUE((totals.delivered > 0U) && (totals.received > 0U) && (totals.rejected > 0U));
    }
}

// =====================================================================================================================
// DIRECTED SCENARIOS

/// The connection is lost for a while, but the deadlines are after its end, so everything has to be delivered.
/// The log takes memory in proportion to the number of pending messages, and it shrinks again afterward.
void test_api_delivery_sim_outages()
{
    struct scenario_t
    {
        cy_us_t     period;      ///< Between the reliable messages.
        std::size_t best_effort; ///< How many best-effort messages are published before each reliable one.
        double      best_effort_loss;
        cy_us_t     outage;
        cy_us_t     timeout;
        std::size_t count;
    };
    for (const scenario_t& x : {
           scenario_t{ 100'000, 0U, 0, 300 * second, 600 * second, 4500U },
           scenario_t{ 10'000, 0U, 0, 60 * second, 300 * second, 15000U },
           scenario_t{ 100'000, 9U, 0.01, 60 * second, 300 * second, 2000U },
         }) {
        simulator_t sim{};
        sim.rng.seed(1U);
        node_t& publisher = add_node(sim, 60 * second);
        node_t& node      = add_node(sim, 60 * second);
        node.outages.emplace_back(10 * second, (10 * second) + x.outage);
        sim.drop = [&](const frame_t& frame) {
            return (frame.data.at(0) == header_msg_be) && sim.chance(x.best_effort_loss);
        };
        const subscriber_t& sub       = subscribe(node, "/t/a", -1);
        const std::size_t   fragments = guarded_heap_allocated_fragments(&node.heap);
        std::size_t         peak      = 0U;
        std::size_t         reliable  = 0U;
        for (std::size_t i = 0U; i < x.count; i++) {
            for (std::size_t k = 0U; k < x.best_effort; k++) {
                publish(publisher, "/t/a");
            }
            publish(publisher, "/t/a", x.timeout);
            spin(sim, x.period);
            peak = std::max(peak, guarded_heap_allocated_fragments(&node.heap));
        }
        while (!publisher.pending.empty()) {
            spin(sim, 10'000);
            peak = std::max(peak, guarded_heap_allocated_fragments(&node.heap));
        }
        for (std::size_t id = 0U; id < sim.records.size(); id++) {
            const record_t& rec = sim.records.at(id);
            TEST_ASSERT_TRUE(!rec.reliable || (rec.success && sub.received.contains(id)));
            reliable += rec.reliable ? 1U : 0U;
        }
        TEST_ASSERT_EQUAL_size_t(x.count, reliable);
        // One block per 128 messages that could not be delivered, plus those with the lost best-effort ones.
        const auto missed = static_cast<std::size_t>(x.outage / x.period) * (x.best_effort + 1U);
        TEST_ASSERT_TRUE((peak - fragments) < ((missed / 128U) + ((x.best_effort_loss > 0) ? 250U : 5U)));
        for (std::size_t i = 0U; i < 1000U; i++) { // Everything is finished now.
            publish(publisher, "/t/a", x.timeout);
            spin(sim, 10'000);
        }
        TEST_ASSERT_TRUE((guarded_heap_allocated_fragments(&node.heap) - fragments) <= 5U);
        finalize(sim);
    }
}

/// Same for streams of responses.
void test_api_delivery_sim_stream_outages()
{
    struct scenario_t
    {
        cy_us_t     period;
        cy_us_t     outage;
        cy_us_t     timeout;
        std::size_t count;
    };
    for (const scenario_t& x : {
           scenario_t{ 100'000, 300 * second, 600 * second, 4500U },
           scenario_t{ 10'000, 60 * second, 120 * second, 10'000U },
         }) {
        simulator_t sim{};
        sim.rng.seed(8U);
        node_t& client = add_node(sim, 10 * second);
        node_t& server = add_node(sim, 10 * second);
        sim.respond    = [&] {
            return stream_t{ .count = x.count, .period = x.period, .timeout = x.timeout, .reliable = 1 };
        };
        subscribe(server, "/t/a", -1);
        spin_for(sim, second);
        request(client, "/t/a", second);
        spin_for(sim, second);
        const std::size_t fragments = guarded_heap_allocated_fragments(&client.heap);
        std::size_t       peak      = 0U;
        client.outages.emplace_back(sim.now, sim.now + x.outage);
        while (!server.streams.empty() || !server.responses.empty()) {
            spin(sim, 10'000);
            peak = std::max(peak, guarded_heap_allocated_fragments(&client.heap));
        }
        TEST_ASSERT_EQUAL_size_t(x.count, sim.responses.size());
        TEST_ASSERT_TRUE(std::ranges::all_of(sim.responses, [](const response_t& r) { return r.success; }));
        const auto missed = static_cast<std::size_t>(x.outage / x.period);
        TEST_ASSERT_TRUE((peak - fragments) < ((missed / 128U) + 5U));
        TEST_ASSERT_TRUE((guarded_heap_allocated_fragments(&client.heap) - fragments) <= 3U);
        finalize(sim);
    }
}

/// One message remains pending for long because one of the subscribers is not reachable, so the other one cannot forget
/// anything. Nevertheless, its log does not grow as long as there are no gaps. The best-effort messages close theirs.
void test_api_delivery_sim_growth_while_pending()
{
    constexpr std::size_t count = 12'800U; // A hundred blocks.
    for (const bool mixed : { false, true }) {
        simulator_t sim{};
        sim.rng.seed(7U);
        node_t& publisher = add_node(sim, 10 * second);
        node_t& node      = add_node(sim, 10 * second);
        node_t& absent    = add_node(sim, 10 * second);
        subscribe(node, "/t/a", -1);
        subscribe(absent, "/t/a", -1);
        spin_for(sim, second);
        publish(publisher, "/t/a", second);
        spin_for(sim, second);
        const std::size_t fragments = guarded_heap_allocated_fragments(&node.heap);
        absent.outages.emplace_back(sim.now, sim.now + (500 * second));
        const std::size_t pending = publish(publisher, "/t/a", 1000 * second);
        for (std::size_t i = 0U; i < count; i++) {
            publish(publisher, "/t/a", (mixed && ((i % 11U) == 0U)) ? 0 : second);
            spin(sim, 10'000);
        }
        TEST_ASSERT_FALSE(sim.records.at(pending).success);
        TEST_ASSERT_TRUE((guarded_heap_allocated_fragments(&node.heap) - fragments) <= (mixed ? 3U : 1U));
        spin_for(sim, 500 * second);
        TEST_ASSERT_TRUE(sim.records.at(pending).success);
        finalize(sim);
    }
}

/// The acknowledgments never get through, or the ordered subscriber must refuse the message because it is too late. In
/// either case, it keeps arriving for much longer than the states are kept, so every copy has to prolong them.
void test_api_delivery_sim_very_long_deadline()
{
    for (const bool ordered : { false, true }) {
        simulator_t sim{};
        sim.rng.seed(2U);
        node_t&             publisher = add_node(sim, second);
        node_t&             node      = add_node(sim, second);
        const subscriber_t& sub       = subscribe(node, "/t/a", ordered ? second : -1);
        spin_for(sim, second);
        std::size_t arrived = 0U;
        bool        lose    = ordered;
        sim.drop            = [&](const frame_t& frame) {
            arrived += (!lose && (frame.data.at(0) == header_msg_rel)) ? 1U : 0U;
            return (frame.data.at(0) == header_msg_ack) || (lose && (frame.data.at(0) == header_msg_rel));
        };
        constexpr cy_us_t timeout = 30 * hour;
        const std::size_t late    = publish(publisher, "/t/a", timeout);
        const std::size_t next    = publish(publisher, "/t/a");
        spin_for(sim, 5 * second);
        TEST_ASSERT_TRUE(sub.received.contains(next));
        lose = false;
        spin_for(sim, timeout, 500'000);
        TEST_ASSERT_TRUE(arrived > 3000U);
        TEST_ASSERT_EQUAL(!ordered, sub.received.contains(late));
        TEST_ASSERT_TRUE(sim.records.at(late).failure);
        finalize(sim);
    }
}

/// The ordered subscriber has only received best-effort messages when the connection is lost. The older reliable
/// message is retransmitted much later, but it must not be delivered anymore. The same applies to the messages that are
/// published after a restart of the publisher.
void test_api_delivery_sim_ordered_best_effort_only()
{
    for (const char* const name : { "/t/a", "/t/>" }) {
        simulator_t sim{};
        sim.rng.seed(3U);
        node_t& publisher = add_node(sim, second);
        node_t& node      = add_node(sim, second);
        advertise(publisher, "/t/a");
        const subscriber_t& sub = subscribe(node, name, second / 2);
        spin_for(sim, 60 * second); // The topic is discovered by the pattern subscriber.
        for (int session = 0; session < 2; session++) {
            sim.drop               = [&](const frame_t& frame) { return frame.data.at(0) == header_msg_rel; };
            const std::size_t late = publish(publisher, "/t/a", 5 * hour);
            const std::size_t next = publish(publisher, "/t/a");
            spin_for(sim, 5 * second);
            TEST_ASSERT_TRUE(sub.received.contains(next));
            sim.drop = {};
            node.outages.emplace_back(sim.now, sim.now + (900 * second));
            spin_for(sim, 1000 * second);
            TEST_ASSERT_FALSE(sub.received.contains(late));
            const std::size_t last = publish(publisher, "/t/a", 60 * second);
            spin_for(sim, 5 * second);
            TEST_ASSERT_TRUE(sub.received.contains(last));
            restart(publisher);
        }
        finalize(sim);
    }
}

/// A copy with a short announced time arrives after another message with a much longer one, whose acknowledgment is
/// lost. The longest time applies.
void test_api_delivery_sim_longest_announced_time_applies()
{
    simulator_t sim{};
    sim.rng.seed(4U);
    node_t&             publisher = add_node(sim, 10 * second);
    node_t&             node      = add_node(sim, 10 * second);
    const subscriber_t& sub       = subscribe(node, "/t/a", -1);
    spin_for(sim, second);
    sim.hold = [](const frame_t& frame) { return frame.data.at(0) == header_msg_rel; }; // The first one is very slow.
    sim.drop = [](const frame_t& frame) { return frame.data.at(0) == header_msg_ack; };
    publish(publisher, "/t/a", second);
    const std::size_t id = publish(publisher, "/t/a", 5 * hour);
    spin_for(sim, 5 * second);
    release(sim);
    spin_for(sim, second);
    TEST_ASSERT_EQUAL_size_t(2U, sub.received.size());
    node.outages.emplace_back(sim.now, sim.now + (900 * second));
    sim.drop = {};
    spin_for(sim, 1000 * second);
    TEST_ASSERT_TRUE(sim.records.at(id).success);
    finalize(sim);
}

/// A best-effort message has to wait in the transmission queue, so others overtake it. It is still not delivered out of
/// order if it is transmitted before its deadline.
void test_api_delivery_sim_best_effort_overtaken_in_queue()
{
    for (const bool reliable : { false, true }) {
        simulator_t sim{};
        sim.rng.seed(8U);
        node_t&             publisher = add_node(sim, second);
        node_t&             node      = add_node(sim, second);
        const subscriber_t& ordered   = subscribe(node, "/t/a", second / 10);
        const subscriber_t& unordered = subscribe(node, "/t/a", -1);
        spin_for(sim, second);
        sim.hold = [&](const frame_t& frame) {
            return (frame.data.at(0) == header_msg_be) && (frame.destination == node.index);
        };
        const std::size_t late = publish(publisher, "/t/a", false, 100 * second);
        const std::size_t next = publish(publisher, "/t/a", reliable, second);
        spin_for(sim, 95 * second);
        TEST_ASSERT_TRUE(ordered.received.contains(next));
        release(sim);
        spin_for(sim, second);
        TEST_ASSERT_FALSE(ordered.received.contains(late));
        TEST_ASSERT_TRUE(unordered.received.contains(late));
        finalize(sim);
    }
}

/// The first message after a restart must be delivered at once, after those of the previous session that are held.
/// Best-effort messages do not get lost if many newer ones overtake them.
void test_api_delivery_sim_restart_and_overtaking()
{
    for (const bool reliable : { false, true }) {
        const cy_us_t timeout = reliable ? (3 * second) : 0;
        simulator_t   sim{};
        sim.rng.seed(5U);
        node_t&             publisher = add_node(sim, 10 * second);
        node_t&             node      = add_node(sim, 10 * second);
        const subscriber_t& ordered   = subscribe(node, "/t/a", 100 * second);
        const subscriber_t& unordered = subscribe(node, "/t/a", -1);
        spin_for(sim, second);
        publish(publisher, "/t/a", timeout);
        spin_for(sim, second);
        TEST_ASSERT_TRUE(ordered.received.contains(0U)); // Nothing precedes it.
        sim.hold = [&](const frame_t& frame) {
            return (frame.data.at(0) == header_msg_be) && (frame.destination == node.index);
        };
        const std::size_t late = publish(publisher, "/t/a");
        const std::size_t next = publish(publisher, "/t/a", timeout);
        spin_for(sim, 50 * second);
        TEST_ASSERT_FALSE(ordered.received.contains(next));
        TEST_ASSERT_TRUE(unordered.received.contains(next));
        restart(publisher);
        const std::size_t first = publish(publisher, "/t/a", timeout);
        spin_for(sim, second);
        TEST_ASSERT_TRUE(ordered.received.contains(next));
        TEST_ASSERT_TRUE(ordered.received.contains(first));
        for (std::size_t i = 0U; i < 1000U; i++) {
            publish(publisher, "/t/a", timeout);
            spin(sim, 1000);
        }
        release(sim);
        spin_for(sim, second);
        TEST_ASSERT_TRUE(unordered.received.contains(late));
        finalize(sim);
    }
}

/// A topic that has to be kept for long because of its log must not hold up the retirement of the others. This is also
/// the case if there are no subscribers anymore; then, the messages do not prolong anything.
void test_api_delivery_sim_retirement()
{
    for (const bool unsubscribe_all : { false, true }) {
        simulator_t sim{};
        sim.rng.seed(6U);
        node_t& publisher = add_node(sim, 10 * second);
        node_t& node      = add_node(sim, 10 * second);
        advertise(publisher, "/t/a");
        advertise(publisher, "/t/b");
        subscribe(node, "/t/>", -1);
        spin_for(sim, 60 * second);
        sim.drop = [&](const frame_t& frame) { return frame.data.at(0) == header_msg_ack; };
        publish(publisher, "/t/a", 1000 * second); // Announces up to 1024 seconds.
        publish(publisher, "/t/b", second);
        spin_for(sim, 2 * second);
        const auto exists = [&](const char* const name) {
            return cy_topic_find_by_name(node.cy, cy_str(name)) != nullptr;
        };
        TEST_ASSERT_TRUE(exists("t/a"));
        TEST_ASSERT_TRUE(exists("t/b"));
        if (unsubscribe_all) {
            unsubscribe(node, 0U);
        } else {
            enter(publisher);
            retire_future(publisher, publisher.pending.begin()->first);
            restart(publisher); // Nobody publishes on these topics anymore.
        }
        spin_for(sim, 590 * second);
        TEST_ASSERT_TRUE(exists("t/a"));
        TEST_ASSERT_TRUE(exists("t/b"));
        spin_for(sim, 20 * second);
        TEST_ASSERT_TRUE(exists("t/a"));
        TEST_ASSERT_FALSE(exists("t/b"));
        spin_for(sim, 410 * second);
        TEST_ASSERT_TRUE(exists("t/a"));
        spin_for(sim, 20 * second);
        TEST_ASSERT_FALSE(exists("t/a"));
        finalize(sim);
    }
}

/// The client accepts a response and then stops using the topic. The server does not receive the acknowledgment until
/// much later, when the topic would have been retired if it was not for the log.
void test_api_delivery_sim_response_after_client_left()
{
    simulator_t sim{};
    sim.rng.seed(9U);
    node_t& client = add_node(sim, 10 * second);
    node_t& server = add_node(sim, 10 * second);
    sim.respond    = [&] { return stream_t{ .count = 1U, .period = second, .timeout = 1000 * second, .reliable = 1 }; };
    subscribe(server, "/t/a", -1);
    spin_for(sim, second);
    sim.drop = [](const frame_t& frame) { return frame.data.at(0) == header_rsp_ack; };
    request(client, "/t/a", second);
    spin_for(sim, second);
    TEST_ASSERT_EQUAL_size_t(1U, sim.responses.size());
    TEST_ASSERT_TRUE(sim.responses.front().received);
    close_request(client, client.requests.begin()->first);
    cy_unadvertise(client.publishers.begin()->second);
    client.publishers.clear();
    client.outages.emplace_back(sim.now, sim.now + (900 * second));
    sim.drop = {};
    spin_for(sim, 950 * second);
    TEST_ASSERT_TRUE(sim.responses.front().success);
    TEST_ASSERT_NOT_NULL(cy_topic_find_by_name(client.cy, cy_str("t/a")));
    spin_for(sim, 300 * second);
    TEST_ASSERT_NULL(cy_topic_find_by_name(client.cy, cy_str("t/a")));
    finalize(sim);
}

/// The pattern subscriber is disconnected for so long that its topic is retired. When the connection is restored, the
/// retransmissions arrive before it discovers the topic again. The publisher must not be told to stop.
void test_api_delivery_sim_rediscovery()
{
    constexpr std::size_t count = 100U;
    for (std::uint64_t seed = 1U; seed <= 10U; seed++) {
        simulator_t sim{};
        sim.rng.seed(seed);
        node_t& publisher = add_node(sim, 10 * second);
        node_t& verbatim  = add_node(sim, 10 * second);
        node_t& pattern   = add_node(sim, 10 * second);
        advertise(publisher, "/t/a");
        subscribe(verbatim, "/t/a", -1);
        const subscriber_t& sub = subscribe(pattern, "/t/>", -1);
        spin_for(sim, 20 * second);
        publish(publisher, "/t/a", second); // The publisher learns about both of them.
        spin_for(sim, 2 * second);
        TEST_ASSERT_EQUAL_size_t(1U, sub.received.size());
        pattern.outages.emplace_back(sim.now, sim.now + (702 * second));
        spin_for(sim, 602 * second);
        for (std::size_t i = 0U; i < count; i++) {
            publish(publisher, "/t/a", 600 * second);
            spin_for(sim, second);
        }
        TEST_ASSERT_NULL(cy_topic_find_by_name(pattern.cy, cy_str("t/a")));
        spin_for(sim, 200 * second);
        TEST_ASSERT_EQUAL_size_t(count + 1U, sub.received.size());
        TEST_ASSERT_TRUE(publisher.pending.empty());
        finalize(sim);
    }
}

/// The publisher is told that the subscriber has left, so it does not have to wait for it until the deadline.
void test_api_delivery_sim_unsubscription()
{
    simulator_t sim{};
    sim.rng.seed(10U);
    node_t& publisher = add_node(sim, 10 * second);
    node_t& first     = add_node(sim, 10 * second);
    node_t& other     = add_node(sim, 10 * second);
    subscribe(first, "/t/a", -1);
    subscribe(other, "/t/a", -1);
    spin_for(sim, second);
    publish(publisher, "/t/a", second);
    spin_for(sim, 2 * second);
    unsubscribe(other, 0U);
    publish(publisher, "/t/a", 1000 * second);
    spin_for(sim, 2 * second);
    TEST_ASSERT_TRUE(publisher.pending.empty());
    TEST_ASSERT_TRUE(sim.records.back().success);
    finalize(sim);
}
} // namespace

extern "C" void setUp() { cy_test_message_reset_counters(); }
extern "C" void tearDown() {}

int main(const int argc, const char* const argv[])
{
    UNITY_BEGIN();
    if (argc > 2) {
        seeds() = { std::strtoull(argv[1], nullptr, 10), std::strtoull(argv[2], nullptr, 10) };
    } else {
        RUN_TEST(test_api_delivery_sim_outages);
        RUN_TEST(test_api_delivery_sim_stream_outages);
        RUN_TEST(test_api_delivery_sim_growth_while_pending);
        RUN_TEST(test_api_delivery_sim_very_long_deadline);
        RUN_TEST(test_api_delivery_sim_ordered_best_effort_only);
        RUN_TEST(test_api_delivery_sim_longest_announced_time_applies);
        RUN_TEST(test_api_delivery_sim_best_effort_overtaken_in_queue);
        RUN_TEST(test_api_delivery_sim_restart_and_overtaking);
        RUN_TEST(test_api_delivery_sim_retirement);
        RUN_TEST(test_api_delivery_sim_response_after_client_left);
        RUN_TEST(test_api_delivery_sim_rediscovery);
        RUN_TEST(test_api_delivery_sim_unsubscription);
    }
    RUN_TEST(test_api_delivery_sim_random);
    return UNITY_END();
}
