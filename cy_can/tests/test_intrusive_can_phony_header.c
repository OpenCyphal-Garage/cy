#include <cy_can.c> // NOLINT(bugprone-suspicious-include)
#include "test_support.h"
#include <unity.h>

static const cy_us_t spin_slice_us = (cy_us_t)10000;

static subject_reader_pinned_t* find_reader(const can_test_node_t* const rx)
{
    return (subject_reader_pinned_t*)canard_find_subscription(
             cy_can_canard(rx->platform), canard_kind_message_13b, 123U)
      ->user_context;
}

// The session layer strips the header, so the received message has to be inspected to see it.
static void check_reception(can_test_node_t* const tx,
                            can_test_node_t* const rx,
                            cy_publisher_t* const  pub,
                            cy_future_t* const     sub,
                            const uint64_t         tag,
                            const uint8_t          log_seqno)
{
    uint8_t payload[20];
    can_test_fill_payload(payload, sizeof(payload), (uint8_t)tag);
    const size_t size = ((tag % 2U) == 0U) ? 3U : sizeof(payload); // Single-frame and multi-frame.
    TEST_ASSERT_EQUAL_INT(
      CY_OK, cy_publish(pub, cy_now(tx->cy) + spin_slice_us, (cy_bytes_t){ .size = size, .data = payload }));
    can_test_spin_pair(tx, rx, 1U, spin_slice_us);
    const cy_arrival_t arrival = cy_arrival_move(sub);
    TEST_ASSERT_NOT_NULL(arrival.message.content);
    TEST_ASSERT_EQUAL_UINT64(256U + cy_can_canard(tx->platform)->node_id, arrival.breadcrumb.remote_id);
    TEST_ASSERT_EQUAL_UINT64(tag, arrival.breadcrumb.message_tag);
    can_test_assert_message_equals(arrival.message.content, payload, size);

    // Type 0, log-seqno, zero log-timeout and log-backlog, log-age -1, evictions 0xFFFFFFFF-123, topic hash, tag.
    uint8_t expected[HEADER_BYTES] = { 0x00U, log_seqno, 0x00U, 0xFFU, 0x84U, 0xFFU, 0xFFU, 0xFFU };
    le_serialize_u64(&expected[8], rapidhash("123", 3U));
    le_serialize_u64(&expected[16], tag);
    TEST_ASSERT_EQUAL_UINT8_ARRAY(expected, ((const can_message_t*)arrival.message.content)->seg0, sizeof(expected));
    cy_message_refcount_dec(arrival.message.content);
}

static void test_intrusive_can_phony_header(void)
{
    can_test_bus_t  bus;
    can_test_node_t tx;
    can_test_node_t rx;
    can_test_bus_init(&bus);
    can_test_node_prepare(&tx, &bus, 1U, false, false);
    can_test_node_prepare(&rx, &bus, 1U, false, false);
    can_test_node_make_platform(&tx, 256U, 0U);
    can_test_node_make_platform(&rx, 256U, 0U);
    can_test_node_make_cy(&tx, "phony_header_tx");
    can_test_node_make_cy(&rx, "phony_header_rx");
    cy_publisher_t* const pub = cy_advertise(tx.cy, cy_str("123#123"));
    cy_future_t*          sub = cy_subscribe(rx.cy, cy_str("123#123"), 64U);
    TEST_ASSERT_NOT_NULL(pub);
    TEST_ASSERT_NOT_NULL(sub);
    can_test_spin_pair(&tx, &rx, 4U, spin_slice_us);

    const uint64_t       baseline    = find_reader(&rx)->phony_tag_baseline;
    static const uint8_t log_seqno[] = { 0U, 1U, 1U, 2U, 2U, 2U, 2U, 3U, 3U, 3U, 3U, 3U, 3U, 3U, 3U, 4U, 4U };
    for (size_t i = 0U; i < sizeof(log_seqno); i++) {
        check_reception(&tx, &rx, pub, sub, baseline + i, log_seqno[i]);
    }
    for (uint8_t i = 5U; i <= 48U; i++) { // The session layer does not support larger ones.
        const uint64_t seqno          = (UINT64_C(1) << i) - 2U;
        find_reader(&rx)->phony_seqno = seqno;
        check_reception(&tx, &rx, pub, sub, baseline + seqno, (uint8_t)(i - 1U));
        check_reception(&tx, &rx, pub, sub, baseline + seqno + 1U, i);
    }

    // The numbering continues if the reader is revived.
    find_reader(&rx)->phony_seqno = 100U;
    cy_future_destroy(sub);
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_once(rx.cy)); // Destroys the reader but does not finalize it yet.
    sub = cy_subscribe(rx.cy, cy_str("123#123"), 64U);
    TEST_ASSERT_NOT_NULL(sub);
    check_reception(&tx, &rx, pub, sub, baseline + 100U, 6U);

    // A new reader is like a restarted publisher.
    cy_future_destroy(sub);
    can_test_spin_pair(&tx, &rx, 4U, spin_slice_us);
    sub = cy_subscribe(rx.cy, cy_str("123#123"), 64U);
    TEST_ASSERT_NOT_NULL(sub);
    const uint64_t new_baseline = find_reader(&rx)->phony_tag_baseline;
    TEST_ASSERT_TRUE((new_baseline - baseline + (UINT64_C(1) << 48U)) > (UINT64_C(1) << 49U)); // Far away.
    check_reception(&tx, &rx, pub, sub, new_baseline, 0U);
    check_reception(&tx, &rx, pub, sub, new_baseline + 1U, 1U);

    cy_unadvertise(pub);
    cy_future_destroy(sub);
    can_test_spin_pair(&tx, &rx, 4U, spin_slice_us);
    can_test_node_destroy(&tx);
    can_test_node_destroy(&rx);
}

void setUp(void) {}

void tearDown(void) {}

int main(void)
{
    UNITY_BEGIN();
    RUN_TEST(test_intrusive_can_phony_header);
    return UNITY_END();
}
