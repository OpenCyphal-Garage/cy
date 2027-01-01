// The session layer recognizes duplicates and restarts of the remotes by the tags and the remote-ID. The messages that
// are sent without a header have neither, so these tests verify that they are not mistaken for old ones.

#include "test_support.h"
#include <unity.h>
#include <string.h>

static const cy_us_t spin_slice_us = (cy_us_t)10000;

enum
{
    message_capacity = 256
};

typedef struct
{
    uint8_t  received[message_capacity]; // How many times each one of them.
    size_t   total;
    size_t   inversions; // How many reliable messages have arrived after a newer reliable one.
    int      last_reliable;
    uint64_t last_remote_id;
} capture_t;

typedef struct
{
    can_test_bus_t  bus;
    can_test_node_t nodes[4];
} fixture_t;

// Reliable messages have odd numbers.
static void on_arrival(cy_future_t* const future)
{
    capture_t* const   self    = (capture_t*)cy_future_context(future).ptr[0];
    const cy_arrival_t arrival = cy_arrival_move(future);
    TEST_ASSERT_NOT_NULL(arrival.message.content);
    uint8_t number = 0U;
    TEST_ASSERT_EQUAL_size_t(1U, cy_message_read(arrival.message.content, 0U, 1U, &number));
    cy_message_refcount_dec(arrival.message.content);
    self->received[number]++;
    self->total++;
    self->last_remote_id = arrival.breadcrumb.remote_id;
    if ((number % 2U) == 1U) {
        self->inversions += (number < self->last_reliable) ? 1U : 0U;
        self->last_reliable = number;
    }
}

static void capture(cy_future_t* const future, capture_t* const out)
{
    TEST_ASSERT_NOT_NULL(future);
    (void)memset(out, 0, sizeof(*out));
    cy_future_context_set(future, (cy_user_context_t){ { out } });
    cy_future_callback_set(future, on_arrival);
}

static void add_node(fixture_t* const self, const size_t index, const char* const home, const cy_us_t now)
{
    can_test_node_prepare(&self->nodes[index], &self->bus, 1U, false, false);
    self->nodes[index].now = now;
    can_test_node_make_platform(&self->nodes[index], 512U, 0U);
    can_test_node_make_cy(&self->nodes[index], home);
}

static void spin(fixture_t* const self, const size_t rounds)
{
    for (size_t i = 0U; i < rounds; i++) {
        for (size_t k = 0U; k < 4U; k++) {
            if (self->nodes[k].cy != NULL) {
                can_test_node_spin(&self->nodes[k], spin_slice_us);
                can_test_node_reset_history(&self->nodes[k]);
            }
        }
    }
}

static uint64_t node_id(const fixture_t* const self, const size_t index)
{
    return cy_can_canard(self->nodes[index].platform)->node_id;
}

// Publishes best-effort messages, starting from the specified number.
static void publish(fixture_t* const self, cy_publisher_t* const pub, const uint8_t first, const uint8_t count)
{
    for (uint8_t i = 0U; i < count; i++) {
        const uint8_t number = (uint8_t)(first + i);
        TEST_ASSERT_EQUAL_INT(
          CY_OK, cy_publish(pub, cy_now(self->nodes[0].cy) + (cy_us_t)1000000, (cy_bytes_t){ 1U, &number, NULL }));
        spin(self, 1U);
    }
    spin(self, 20U);
}

// The best-effort messages have no header, the reliable ones do. All acknowledgments are lost at first.
static void test_api_can_mixed_messages_from_one_node(void)
{
    fixture_t fix;
    (void)memset(&fix, 0, sizeof(fix));
    can_test_bus_init(&fix.bus);
    add_node(&fix, 0U, "sessions_mixed_pub", 0);
    add_node(&fix, 1U, "sessions_mixed_sub", 0);
    cy_publisher_t* const pub = cy_advertise(fix.nodes[0].cy, cy_str("300#300"));
    TEST_ASSERT_NOT_NULL(pub);
    capture_t          unordered;
    capture_t          ordered;
    cy_future_t* const sub_unordered = cy_subscribe(fix.nodes[1].cy, cy_str("300#300"), 64U);
    cy_future_t* const sub_ordered   = cy_subscribe_ordered(fix.nodes[1].cy, cy_str("300#300"), 64U, (cy_us_t)3000000);
    capture(sub_unordered, &unordered);
    capture(sub_ordered, &ordered);
    spin(&fix, 10U);

    cy_future_t* futures[20] = { NULL };
    for (uint8_t i = 0U; i < 40U; i++) {
        fix.nodes[0].drop_tx[0]   = (i % 7U) == 3U; // Some of the reliable messages are also lost at first.
        fix.nodes[1].drop_tx[0]   = i < 30U;
        const cy_us_t    deadline = cy_now(fix.nodes[0].cy) + (cy_us_t)20000000;
        const cy_bytes_t message  = { 1U, &i, NULL };
        if ((i % 2U) == 1U) {
            futures[i / 2U] = cy_publish_reliable(pub, deadline, message);
            TEST_ASSERT_NOT_NULL(futures[i / 2U]);
        } else {
            TEST_ASSERT_EQUAL_INT(CY_OK, cy_publish(pub, deadline, message));
        }
        spin(&fix, 3U);
    }
    fix.nodes[0].drop_tx[0] = false;
    spin(&fix, 1000U);
    for (uint8_t i = 0U; i < 40U; i++) {
        if ((i % 2U) == 1U) {
            TEST_ASSERT_TRUE(cy_future_done(futures[i / 2U]));
            TEST_ASSERT_EQUAL_INT(CY_OK, cy_future_error(futures[i / 2U]));
            cy_future_destroy(futures[i / 2U]);
        }
        const uint8_t expected = ((i % 2U) == 1U) || ((i % 7U) != 3U) ? 1U : 0U;
        TEST_ASSERT_EQUAL_UINT8(expected, unordered.received[i]);
        TEST_ASSERT_EQUAL_UINT8(expected, ordered.received[i]);
    }
    TEST_ASSERT_EQUAL_size_t(0U, ordered.inversions);

    cy_unadvertise(pub);
    cy_future_destroy(sub_unordered);
    cy_future_destroy(sub_ordered);
    spin(&fix, 4U);
    can_test_node_destroy(&fix.nodes[0]);
    can_test_node_destroy(&fix.nodes[1]);
}

// The numbering of the messages without a header starts anew with every reader, whereas the topic remembers the remote.
static void test_api_can_resubscription(void)
{
    fixture_t fix;
    (void)memset(&fix, 0, sizeof(fix));
    can_test_bus_init(&fix.bus);
    add_node(&fix, 0U, "sessions_resub_pub", 0);
    add_node(&fix, 1U, "sessions_resub_sub", 0);
    cy_publisher_t* const pub = cy_advertise(fix.nodes[0].cy, cy_str("301#301"));
    TEST_ASSERT_NOT_NULL(pub);
    for (size_t i = 0U; i < 5U; i++) {
        capture_t          cap;
        cy_future_t* const sub = cy_subscribe_ordered(fix.nodes[1].cy, cy_str("301#301"), 64U, (cy_us_t)50000);
        capture(sub, &cap);
        spin(&fix, 2U);
        publish(&fix, pub, 0U, 50U);
        for (uint8_t k = 0U; k < 50U; k++) {
            TEST_ASSERT_EQUAL_UINT8(1U, cap.received[k]);
        }
        cy_future_destroy(sub);
        spin(&fix, 5U); // The old reader is finalized.
    }
    cy_unadvertise(pub);
    spin(&fix, 4U);
    can_test_node_destroy(&fix.nodes[0]);
    can_test_node_destroy(&fix.nodes[1]);
}

// The subject depends on whether the oldest node pins the topic. There are two nodes that are older than the others but
// are not heard at first; they disagree with each other.
static void test_api_can_topic_moves_to_another_subject_and_back(void)
{
    static const cy_us_t second = 1000000;
    fixture_t            fix;
    (void)memset(&fix, 0, sizeof(fix));
    can_test_bus_init(&fix.bus);
    add_node(&fix, 3U, "sessions_move_oldest", 0);
    add_node(&fix, 2U, "sessions_move_older", 100000 * second);
    fix.nodes[2].drop_tx[0]    = true;
    fix.nodes[3].drop_tx[0]    = true;
    cy_publisher_t* const pub2 = cy_advertise(fix.nodes[2].cy, cy_str("/302"));
    cy_publisher_t* const pub3 = cy_advertise(fix.nodes[3].cy, cy_str("/302#302"));
    TEST_ASSERT_NOT_NULL(pub2);
    TEST_ASSERT_NOT_NULL(pub3);
    fix.nodes[2].now = 101000 * second;
    fix.nodes[3].now = 101000 * second;
    add_node(&fix, 0U, "sessions_move_pub", 101000 * second);
    add_node(&fix, 1U, "sessions_move_sub", 101000 * second);
    cy_publisher_t* const pub = cy_advertise(fix.nodes[0].cy, cy_str("/302#302"));
    TEST_ASSERT_NOT_NULL(pub);
    capture_t          cap;
    cy_future_t* const sub = cy_subscribe_ordered(fix.nodes[1].cy, cy_str("/302#302"), 64U, second / 20);
    capture(sub, &cap);
    spin(&fix, 10U);

    publish(&fix, pub, 0U, 50U);
    TEST_ASSERT_EQUAL_size_t(50U, cap.total);
    TEST_ASSERT_EQUAL_UINT64(256U + node_id(&fix, 0U), cap.last_remote_id);
    fix.nodes[2].drop_tx[0] = false;
    spin(&fix, 1000U);
    publish(&fix, pub, 50U, 50U);
    TEST_ASSERT_EQUAL_size_t(100U, cap.total);
    TEST_ASSERT_EQUAL_UINT64(node_id(&fix, 0U), cap.last_remote_id); // The header is only omitted on pinned subjects.
    fix.nodes[3].drop_tx[0] = false;
    spin(&fix, 1000U);
    publish(&fix, pub, 100U, 50U);
    TEST_ASSERT_EQUAL_size_t(150U, cap.total);
    TEST_ASSERT_EQUAL_UINT64(256U + node_id(&fix, 0U), cap.last_remote_id);
    for (uint8_t i = 0U; i < 150U; i++) {
        TEST_ASSERT_EQUAL_UINT8(1U, cap.received[i]);
    }

    cy_unadvertise(pub);
    cy_unadvertise(pub2);
    cy_unadvertise(pub3);
    cy_future_destroy(sub);
    spin(&fix, 4U);
    for (size_t i = 0U; i < 4U; i++) {
        can_test_node_destroy(&fix.nodes[i]);
    }
}

void setUp(void) {}

void tearDown(void) {}

int main(void)
{
    UNITY_BEGIN();
    RUN_TEST(test_api_can_mixed_messages_from_one_node);
    RUN_TEST(test_api_can_resubscription);
    RUN_TEST(test_api_can_topic_moves_to_another_subject_and_back);
    return UNITY_END();
}
