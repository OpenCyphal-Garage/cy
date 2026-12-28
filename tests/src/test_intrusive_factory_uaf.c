// Regression tests for C1: the expired states must not be released while a new one is being inserted into the same
// tree, because cavl2_find_or_insert() keeps a pointer to the parent of the new node. Hence, the cleanup is done before
// that. These tests drive the real cy_on_message() path and assert structurally that the expired states are reaped, the
// new entry is created, and the surviving tree is a well-formed single node.

#include <cy.c> // NOLINT(bugprone-suspicious-include)
#include "intrusive_message_fixture.h"

// The new states are inserted while the expired ones are being cleaned up, a few at a time.
static void test_session_cleanup_during_insert(void)
{
    msg_fixture_t fix;
    fixture_init(&fix);

    cy_future_t* const sub = cy_subscribe(fix.cy, cy_str("uaf/x"), 64U);
    TEST_ASSERT_NOT_NULL(sub);
    cy_topic_t* const topic = cy_topic_find_by_name(fix.cy, cy_str("uaf/x"));
    TEST_ASSERT_NOT_NULL(topic);

    // Populate the per-remote session tree with several entries. Spread the remote-IDs so the tree gains depth and its
    // removal rotates. Do NOT spin (which would let poll() pre-sweep) -- only cy_on_message.
    const uint64_t remotes[] = { 50U, 20U, 80U, 10U, 30U, 70U, 90U, 40U, 60U };
    const size_t   n_remotes = sizeof(remotes) / sizeof(remotes[0]);
    for (size_t i = 0; i < n_remotes; i++) {
        inject_message_from(&fix, topic, remotes[i], true, 1000U + i, (byte_t)(i + 1U));
    }
    for (size_t i = 0; i < n_remotes; i++) { // all entries present before staleness
        TEST_ASSERT_NOT_NULL(find_session(topic, remotes[i]));
    }
    fix.now += session_lifetime(15U, 0) + 1; // Let every entry expire.

    // Reliable messages from a brand-new remote drive the insert and the cleanup.
    const uint64_t new_remote = 999U;
    for (size_t i = 0; i <= (n_remotes / RXLOG_CLEANUP_VISITS); i++) {
        inject_message_from(&fix, topic, new_remote, true, 5000U + i, 0xAAU);
        TEST_ASSERT_NOT_NULL(find_session(topic, new_remote));
    }

    // Structural post-conditions: the stale entries were reaped, exactly the new entry remains, tree well-formed.
    for (size_t i = 0; i < n_remotes; i++) {
        TEST_ASSERT_NULL(find_session(topic, remotes[i]));
    }
    cy_tree_t* const root = topic->sub_log.logs;
    TEST_ASSERT_NOT_NULL(root);
    TEST_ASSERT_NULL(root->up);
    TEST_ASSERT_NULL(root->lr[0]);
    TEST_ASSERT_NULL(root->lr[1]);
    TEST_ASSERT_EQUAL_PTR(root, find_session(topic, new_remote));

    cy_future_destroy(sub);
    fixture_teardown(&fix);
}

// The reordering variant. The ordering states belong to the sessions, so they expire along with them.
static void test_reordering_cleanup_during_insert(void)
{
    msg_fixture_t fix;
    fixture_init(&fix);

    cy_future_t* const sub_future = cy_subscribe_ordered(fix.cy, cy_str("uaf/r"), 64U, 50 * KILO);
    TEST_ASSERT_NOT_NULL(sub_future);
    cy_topic_t* const topic = cy_topic_find_by_name(fix.cy, cy_str("uaf/r"));
    TEST_ASSERT_NOT_NULL(topic);
    subscriber_t* const sub = topic_only_subscriber(topic);

    // One reordering state per distinct remote (keyed by remote-ID, topic hash). Spread the IDs for tree depth.
    const uint64_t remotes[] = { 50U, 20U, 80U, 10U, 30U, 70U, 90U, 40U, 60U };
    const size_t   n_remotes = sizeof(remotes) / sizeof(remotes[0]);
    for (size_t i = 0; i < n_remotes; i++) {
        inject_message_from(&fix, topic, remotes[i], false, 1000U + i, (byte_t)(i + 1U));
    }
    for (size_t i = 0; i < n_remotes; i++) { // all >=8 states present -> removal rotates the tree, not a lone root free
        TEST_ASSERT_NOT_NULL(find_reordering_state(sub, topic, remotes[i]));
    }

    // Let every session expire (no spin -> poll() does not pre-sweep).
    fix.now += session_lifetime(15U, 50 * KILO) + 1;

    const uint64_t new_remote = 999U;
    for (size_t i = 0; i <= (n_remotes / RXLOG_CLEANUP_VISITS); i++) {
        inject_message_from(&fix, topic, new_remote, false, 5000U + i, 0xAAU);
        TEST_ASSERT_NOT_NULL(find_reordering_state(sub, topic, new_remote));
    }
    TEST_ASSERT_EQUAL_UINT64(n_remotes, cy_arrival_count(sub_future)); // The messages that were held.

    // Structural post-conditions: stale states reaped, exactly the new state remains, tree well-formed.
    for (size_t i = 0; i < n_remotes; i++) {
        TEST_ASSERT_NULL(find_session(topic, remotes[i]));
    }
    cy_tree_t* const root = sub->index_reordering_by_session;
    TEST_ASSERT_NOT_NULL(root);
    TEST_ASSERT_NULL(root->up);
    TEST_ASSERT_NULL(root->lr[0]);
    TEST_ASSERT_NULL(root->lr[1]);
    const reordering_t* const nd = CAVL2_TO_OWNER(root, reordering_t, index);
    TEST_ASSERT_EQUAL_PTR(find_session(topic, new_remote), nd->session);
    TEST_ASSERT_EQUAL_PTR(topic, nd->topic);

    cy_future_destroy(sub_future);
    fixture_teardown(&fix);
}

void setUp(void) {}
void tearDown(void) {}

int main(void)
{
    UNITY_BEGIN();
    RUN_TEST(test_session_cleanup_during_insert);
    RUN_TEST(test_reordering_cleanup_during_insert);
    return UNITY_END();
}
