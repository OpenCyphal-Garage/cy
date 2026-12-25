#include "test_support.h"
#include <cy_can_socketcan.h>
#include <unity.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

typedef struct
{
    size_t calls;
} socketcan_server_t;

typedef struct
{
    char a[16];
    char b[16];
} iface_pair_t;

static char* iface_name_buffer(void)
{
    static char value[16] = { 0 };
    return value;
}

static iface_pair_t* iface_pair_buffer(void)
{
    static iface_pair_t value = { { 0 }, { 0 } };
    return &value;
}

static void sleep_2ms(void)
{
    const struct timespec ts = { .tv_sec = 0, .tv_nsec = 2 * 1000 * 1000 };
    (void)nanosleep(&ts, NULL);
}

static int run_cmd(const char* const command)
{
    TEST_ASSERT_NOT_NULL(command);
    return system(command); // NOLINT(cert-env33-c)
}

static int skip_with_reason(const char* const reason)
{
    (void)fprintf(stderr, "SKIP: %s\n", reason);
    return CAN_TEST_SKIP_CODE;
}

static int provision_vcan_interface(char* const out_name, const size_t out_size)
{
    char                command[256];
    const unsigned long tag = (unsigned long)getpid() % 100000UL;
    TEST_ASSERT_NOT_NULL(out_name);
    TEST_ASSERT_TRUE(out_size >= sizeof(iface_name_buffer()[0]) * 16U);
    (void)snprintf(out_name, out_size, "vcan%05lu", tag);

    if (run_cmd("command -v ip >/dev/null 2>&1") != 0) {
        return skip_with_reason("ip tool is unavailable");
    }
    if (run_cmd("sudo -n true >/dev/null 2>&1") != 0) {
        return skip_with_reason("passwordless sudo is unavailable");
    }
    if (run_cmd("sudo -n modprobe vcan >/dev/null 2>&1") != 0) {
        return skip_with_reason("vcan kernel module could not be loaded");
    }

    (void)snprintf(command, sizeof(command), "sudo -n ip link add dev %s type vcan >/dev/null 2>&1", out_name);
    if (run_cmd(command) != 0) {
        return skip_with_reason("failed to create vcan interface");
    }

    (void)snprintf(command, sizeof(command), "sudo -n ip link set dev %s up >/dev/null 2>&1", out_name);
    if (run_cmd(command) != 0) {
        (void)snprintf(command, sizeof(command), "sudo -n ip link del dev %s >/dev/null 2>&1", out_name);
        (void)run_cmd(command);
        return skip_with_reason("failed to bring vcan interface up");
    }
    return 0;
}

static void destroy_vcan_interface(const char* const iface_name)
{
    char command[256];
    if ((iface_name == NULL) || (iface_name[0] == '\0')) {
        return;
    }
    (void)snprintf(command, sizeof(command), "sudo -n ip link del dev %s >/dev/null 2>&1", iface_name);
    (void)run_cmd(command);
}

static int provision_vxcan_pair(iface_pair_t* const out_pair)
{
    char                command[256];
    const unsigned long tag = (unsigned long)getpid() % 10000UL;
    TEST_ASSERT_NOT_NULL(out_pair);
    (void)snprintf(out_pair->a, sizeof(out_pair->a), "vx%04lua", tag);
    (void)snprintf(out_pair->b, sizeof(out_pair->b), "vx%04lub", tag);

    if (run_cmd("command -v ip >/dev/null 2>&1") != 0) {
        return skip_with_reason("ip tool is unavailable");
    }
    if (run_cmd("sudo -n true >/dev/null 2>&1") != 0) {
        return skip_with_reason("passwordless sudo is unavailable");
    }

    (void)snprintf(command,
                   sizeof(command),
                   "sudo -n ip link add dev %s type vxcan peer name %s >/dev/null 2>&1",
                   out_pair->a,
                   out_pair->b);
    if (run_cmd(command) != 0) {
        return skip_with_reason("failed to create vxcan interface pair");
    }

    (void)snprintf(command, sizeof(command), "sudo -n ip link set dev %s mtu 16 >/dev/null 2>&1", out_pair->a);
    if (run_cmd(command) != 0) {
        destroy_vcan_interface(out_pair->a);
        return skip_with_reason("failed to configure vxcan classic MTU");
    }
    (void)snprintf(command, sizeof(command), "sudo -n ip link set dev %s mtu 16 >/dev/null 2>&1", out_pair->b);
    if (run_cmd(command) != 0) {
        destroy_vcan_interface(out_pair->a);
        return skip_with_reason("failed to configure vxcan peer classic MTU");
    }
    (void)snprintf(command, sizeof(command), "sudo -n ip link set dev %s up >/dev/null 2>&1", out_pair->a);
    if (run_cmd(command) != 0) {
        destroy_vcan_interface(out_pair->a);
        return skip_with_reason("failed to bring vxcan interface up");
    }
    (void)snprintf(command, sizeof(command), "sudo -n ip link set dev %s up >/dev/null 2>&1", out_pair->b);
    if (run_cmd(command) != 0) {
        destroy_vcan_interface(out_pair->a);
        return skip_with_reason("failed to bring vxcan peer up");
    }
    return 0;
}

static void destroy_vxcan_pair(const iface_pair_t* const iface_pair)
{
    if (iface_pair == NULL) {
        return;
    }
    destroy_vcan_interface(iface_pair->a);
}

static void spin_pair(cy_t* const cy_a, cy_t* const cy_b, const size_t iterations)
{
    TEST_ASSERT_NOT_NULL(cy_a);
    TEST_ASSERT_NOT_NULL(cy_b);
    for (size_t i = 0U; i < iterations; i++) {
        TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_until(cy_a, cy_now(cy_a) + (cy_us_t)2000));
        TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_until(cy_b, cy_now(cy_b) + (cy_us_t)2000));
        sleep_2ms();
    }
}

static void on_socketcan_request(cy_future_t* const future)
{
    socketcan_server_t* const state = (socketcan_server_t*)cy_future_context(future).ptr[0];
    TEST_ASSERT_NOT_NULL(state);
    if (!cy_future_done(future)) {
        return;
    }
    {
        const uint8_t response[] = { 0x91U, 0x92U, 0x93U };
        cy_arrival_t  arrival    = cy_arrival_move(future);
        if (arrival.message.content == NULL) {
            return;
        }
        state->calls++;
        TEST_ASSERT_EQUAL_INT(CY_OK,
                              cy_respond(&arrival.breadcrumb,
                                         cy_now(arrival.breadcrumb.cy) + 300000,
                                         (cy_bytes_t){ sizeof(response), response, NULL }));
        cy_message_refcount_dec(arrival.message.content);
    }
}

static void test_api_can_socketcan_e2e_smoke(void)
{
    const char*        ifaces[1]     = { iface_name_buffer() };
    const uint8_t      pub_payload[] = { 0x81U, 0x82U, 0x83U, 0x84U };
    const uint8_t      req_payload[] = { 0xA1U, 0xA2U };
    const uint8_t      rsp_payload[] = { 0x91U, 0x92U, 0x93U };
    socketcan_server_t server_state;
    cy_platform_t*     platform_a = NULL;
    cy_platform_t*     platform_b = NULL;
    cy_t*              cy_a       = NULL;
    cy_t*              cy_b       = NULL;
    cy_future_t*       sub        = NULL;
    cy_publisher_t*    pub        = NULL;
    cy_publisher_t*    client     = NULL;
    cy_future_t*       server_sub = NULL;
    cy_future_t*       req        = NULL;
    (void)memset(&server_state, 0, sizeof(server_state));

    platform_a = cy_can_socketcan_new(1U, ifaces, 256U);
    platform_b = cy_can_socketcan_new(1U, ifaces, 256U);
    TEST_ASSERT_NOT_NULL(platform_a);
    TEST_ASSERT_NOT_NULL(platform_b);

    cy_a = cy_new(platform_a, cy_str("socketcan_a"), (cy_str_t){ 0U, NULL });
    cy_b = cy_new(platform_b, cy_str("socketcan_b"), (cy_str_t){ 0U, NULL });
    TEST_ASSERT_NOT_NULL(cy_a);
    TEST_ASSERT_NOT_NULL(cy_b);

    sub = cy_subscribe(cy_b, cy_str("500#500"), 64U);
    pub = cy_advertise(cy_a, cy_str("500#500"));
    TEST_ASSERT_NOT_NULL(sub);
    TEST_ASSERT_NOT_NULL(pub);

    TEST_ASSERT_EQUAL_INT(
      CY_OK, cy_publish(pub, cy_now(cy_a) + 300000, (cy_bytes_t){ sizeof(pub_payload), pub_payload, NULL }));
    for (size_t i = 0U; (i < 200U) && !cy_future_done(sub); i++) {
        spin_pair(cy_a, cy_b, 1U);
    }
    TEST_ASSERT_TRUE(cy_future_done(sub));
    {
        uint8_t            received[16];
        const cy_arrival_t arrival = cy_arrival_move(sub);
        TEST_ASSERT_NOT_NULL(arrival.message.content);
        TEST_ASSERT_EQUAL_size_t(sizeof(pub_payload), cy_message_size(arrival.message.content));
        TEST_ASSERT_EQUAL_size_t(sizeof(pub_payload),
                                 cy_message_read(arrival.message.content, 0U, sizeof(received), received));
        TEST_ASSERT_EQUAL_UINT8_ARRAY(pub_payload, received, sizeof(pub_payload));
        cy_message_refcount_dec(arrival.message.content);
    }

    client     = cy_advertise_client(cy_a, cy_str("501#501"), 64U);
    server_sub = cy_subscribe(cy_b, cy_str("501#501"), 64U);
    TEST_ASSERT_NOT_NULL(client);
    TEST_ASSERT_NOT_NULL(server_sub);
    {
        cy_user_context_t ctx = CY_USER_CONTEXT_EMPTY;
        ctx.ptr[0]            = &server_state;
        cy_future_context_set(server_sub, ctx);
        cy_future_callback_set(server_sub, on_socketcan_request);
    }
    spin_pair(cy_a, cy_b, 8U);

    req = cy_request(client, cy_now(cy_a) + 300000, 100000, (cy_bytes_t){ sizeof(req_payload), req_payload, NULL });
    TEST_ASSERT_NOT_NULL(req);
    for (size_t i = 0U; (i < 200U) && (cy_response_count(req) == 0U); i++) {
        spin_pair(cy_a, cy_b, 1U);
    }
    TEST_ASSERT_EQUAL_size_t(1U, server_state.calls);
    TEST_ASSERT_TRUE(cy_response_count(req) > 0U);
    {
        uint8_t             received[16] = { 0 };
        const cy_response_t response     = cy_response_move(req);
        TEST_ASSERT_NOT_NULL(response.message.content);
        TEST_ASSERT_TRUE(cy_message_size(response.message.content) >= sizeof(rsp_payload));
        TEST_ASSERT_EQUAL_size_t(sizeof(rsp_payload),
                                 cy_message_read(response.message.content, 0U, sizeof(rsp_payload), received));
        TEST_ASSERT_EQUAL_UINT8_ARRAY(rsp_payload, received, sizeof(rsp_payload));
        cy_message_refcount_dec(response.message.content);
    }

    cy_future_destroy(req);
    cy_unadvertise(client);
    cy_future_destroy(server_sub);
    cy_unadvertise(pub);
    cy_future_destroy(sub);
    spin_pair(cy_a, cy_b, 8U);
    cy_destroy(cy_a);
    cy_destroy(cy_b);
    cy_can_socketcan_destroy(platform_a);
    cy_can_socketcan_destroy(platform_b);
}

static void test_api_can_socketcan_e2e_gossip_classic_vxcan(void)
{
    const uint8_t   pub_payload[] = { 0x41U, 0x42U, 0x43U, 0x44U };
    iface_pair_t*   ifaces        = iface_pair_buffer();
    cy_platform_t*  platform_a    = NULL;
    cy_platform_t*  platform_b    = NULL;
    cy_t*           cy_a          = NULL;
    cy_t*           cy_b          = NULL;
    cy_future_t*    sub           = NULL;
    cy_publisher_t* pub           = NULL;
    const char*     iface_a[1]    = { ifaces->a };
    const char*     iface_b[1]    = { ifaces->b };

    if (provision_vxcan_pair(ifaces) != 0) {
        TEST_IGNORE_MESSAGE("classic vxcan pair is unavailable");
    }

    platform_a = cy_can_socketcan_new(1U, iface_a, 256U);
    platform_b = cy_can_socketcan_new(1U, iface_b, 256U);
    TEST_ASSERT_NOT_NULL(platform_a);
    TEST_ASSERT_NOT_NULL(platform_b);

    cy_a = cy_new(platform_a, cy_str("socketcan_classic_a"), (cy_str_t){ 0U, NULL });
    cy_b = cy_new(platform_b, cy_str("socketcan_classic_b"), (cy_str_t){ 0U, NULL });
    TEST_ASSERT_NOT_NULL(cy_a);
    TEST_ASSERT_NOT_NULL(cy_b);

    sub = cy_subscribe(cy_b, cy_str("demo/>"), 64U);
    pub = cy_advertise(cy_a, cy_str("demo/time"));
    TEST_ASSERT_NOT_NULL(sub);
    TEST_ASSERT_NOT_NULL(pub);

    spin_pair(cy_a, cy_b, 32U);
    TEST_ASSERT_EQUAL_INT(
      CY_OK, cy_publish(pub, cy_now(cy_a) + 300000, (cy_bytes_t){ sizeof(pub_payload), pub_payload, NULL }));
    for (size_t i = 0U; (i < 200U) && !cy_future_done(sub); i++) {
        spin_pair(cy_a, cy_b, 1U);
    }
    TEST_ASSERT_TRUE(cy_future_done(sub));
    {
        uint8_t                 received[16] = { 0 };
        const cy_arrival_t      arrival      = cy_arrival_move(sub);
        const cy_topic_t* const topic        = cy_topic_find_by_hash(cy_b, arrival.breadcrumb.topic_hash);
        TEST_ASSERT_NOT_NULL(arrival.message.content);
        TEST_ASSERT_NOT_NULL(topic);
        TEST_ASSERT_EQUAL_size_t(sizeof("demo/time") - 1U, cy_topic_name(topic).len);
        TEST_ASSERT_EQUAL_MEMORY("demo/time", cy_topic_name(topic).str, cy_topic_name(topic).len);
        TEST_ASSERT_EQUAL_size_t(sizeof(pub_payload), cy_message_size(arrival.message.content));
        TEST_ASSERT_EQUAL_size_t(sizeof(pub_payload),
                                 cy_message_read(arrival.message.content, 0U, sizeof(received), received));
        TEST_ASSERT_EQUAL_UINT8_ARRAY(pub_payload, received, sizeof(pub_payload));
        cy_message_refcount_dec(arrival.message.content);
    }

    cy_unadvertise(pub);
    cy_future_destroy(sub);
    spin_pair(cy_a, cy_b, 8U);
    cy_destroy(cy_a);
    cy_destroy(cy_b);
    cy_can_socketcan_destroy(platform_a);
    cy_can_socketcan_destroy(platform_b);
    destroy_vxcan_pair(ifaces);
}

void setUp(void) {}

void tearDown(void) {}

static void ip_link(const char* const action, const char* const iface_name, const char* const arguments)
{
    char command[256];
    (void)snprintf(
      command, sizeof(command), "sudo -n ip link %s dev %s %s >/dev/null 2>&1", action, iface_name, arguments);
    TEST_ASSERT_EQUAL_INT(0, run_cmd(command));
}

// The CPU time taken by the process while spinning, as a fraction of the given time.
static double spin_and_measure_load(cy_t* const cy, const cy_us_t duration)
{
    const clock_t before = clock();
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_until(cy, cy_now(cy) + duration));
    return ((double)(clock() - before) / (double)CLOCKS_PER_SEC) / ((double)duration * 1e-6);
}

// There must be no busy loop while the interface is down. The messages are sent when it is up again.
static void test_api_can_socketcan_e2e_interface_down(void)
{
    const char*          iface      = iface_name_buffer();
    cy_platform_t* const platform_a = cy_can_socketcan_new(1U, &iface, 1000U);
    cy_platform_t* const platform_b = cy_can_socketcan_new(1U, &iface, 1000U);
    TEST_ASSERT_NOT_NULL(platform_a);
    TEST_ASSERT_NOT_NULL(platform_b);
    cy_t* const cy_a = cy_new(platform_a, cy_str("down_a"), cy_str(""));
    cy_t* const cy_b = cy_new(platform_b, cy_str("down_b"), cy_str(""));
    TEST_ASSERT_NOT_NULL(cy_a);
    TEST_ASSERT_NOT_NULL(cy_b);
    cy_publisher_t* const pub = cy_advertise(cy_a, cy_str("500#500"));
    cy_future_t* const    sub = cy_subscribe(cy_b, cy_str("500#500"), 64U);
    TEST_ASSERT_NOT_NULL(pub);
    TEST_ASSERT_NOT_NULL(sub);
    const canard_t* const canard = cy_can_canard(platform_a);
    const cy_bytes_t      msg    = { .size = 3U, .data = "abc", .next = NULL };
    spin_pair(cy_a, cy_b, 100U);
    TEST_ASSERT_EQUAL_size_t(0U, canard->tx.queue_size);

    ip_link("set", iface, "down");
    TEST_ASSERT_TRUE(spin_and_measure_load(cy_a, 300000) < 0.5); // Idle.
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_publish(pub, cy_now(cy_a) + 10000000, msg));
    TEST_ASSERT_TRUE(spin_and_measure_load(cy_a, 300000) < 0.5);
    TEST_ASSERT_TRUE(canard->tx.queue_size > 0U);
    TEST_ASSERT_EQUAL_UINT64(0U, cy_arrival_count(sub));
    ip_link("set", iface, "up");
    spin_pair(cy_a, cy_b, 100U);
    TEST_ASSERT_EQUAL_size_t(0U, canard->tx.queue_size);
    TEST_ASSERT_EQUAL_UINT64(1U, cy_arrival_count(sub));

    // The state of the interface has changed while there was nothing to send, but the first message must not be lost.
    ip_link("set", iface, "down");
    spin_pair(cy_a, cy_b, 10U);
    ip_link("set", iface, "up");
    spin_pair(cy_a, cy_b, 10U);
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_publish(pub, cy_now(cy_a) + 10000000, msg));
    spin_pair(cy_a, cy_b, 100U);
    TEST_ASSERT_EQUAL_UINT64(2U, cy_arrival_count(sub));

    cy_future_destroy(sub);
    cy_unadvertise(pub);
    spin_pair(cy_a, cy_b, 1U);
    cy_destroy(cy_a);
    cy_destroy(cy_b);
    cy_can_socketcan_destroy(platform_a);
    cy_can_socketcan_destroy(platform_b);
}

// A removed interface is used again after it is back, both for transmission and reception.
static void test_api_can_socketcan_e2e_interface_removed(void)
{
    const char* const iface = iface_name_buffer();
    char              spare[16]; // Only used by one of the nodes, so the redundant interface has a different index.
    char              decoy[16];
    char              rename[32];
    (void)snprintf(spare, sizeof(spare), "y%.14s", iface);
    (void)snprintf(decoy, sizeof(decoy), "x%.14s", iface);
    (void)snprintf(rename, sizeof(rename), "name %s", decoy);
    ip_link("add", spare, "type vcan");
    ip_link("set", spare, "up");
    const char* const    ifaces[2]  = { spare, iface };
    cy_platform_t* const platform_a = cy_can_socketcan_new(2U, ifaces, 1000U);
    cy_platform_t* const platform_b = cy_can_socketcan_new(1U, &iface, 1000U);
    TEST_ASSERT_NOT_NULL(platform_a);
    TEST_ASSERT_NOT_NULL(platform_b);
    cy_t* const cy_a = cy_new(platform_a, cy_str("removed_a"), cy_str(""));
    cy_t* const cy_b = cy_new(platform_b, cy_str("removed_b"), cy_str(""));
    TEST_ASSERT_NOT_NULL(cy_a);
    TEST_ASSERT_NOT_NULL(cy_b);
    cy_publisher_t* const pub = cy_advertise(cy_a, cy_str("500#500"));
    cy_future_t* const    sub = cy_subscribe(cy_b, cy_str("500#500"), 64U);
    TEST_ASSERT_NOT_NULL(pub);
    TEST_ASSERT_NOT_NULL(sub);
    const cy_bytes_t msg = { .size = 3U, .data = "abc", .next = NULL };
    spin_pair(cy_a, cy_b, 100U);

    const canard_t* const canard = cy_can_canard(platform_a);
    for (size_t i = 0U; i < 2U; i++) {
        destroy_vcan_interface(iface);
        TEST_ASSERT_TRUE(spin_and_measure_load(cy_a, 300000) < 0.5);
        TEST_ASSERT_TRUE(spin_and_measure_load(cy_b, 300000) < 0.5);
        TEST_ASSERT_EQUAL_INT(CY_OK, cy_publish(pub, cy_now(cy_a) + 10000000, msg));
        spin_pair(cy_a, cy_b, 1U);
        TEST_ASSERT_TRUE(canard->tx.queue_size > 0U);
        // Another interface has the same name for a while before it is renamed, like udev does. It must not be used.
        ip_link("add", iface, "type vcan");
        spin_pair(cy_a, cy_b, 50U);
        ip_link("set", iface, rename);
        ip_link("add", iface, "type vcan");
        ip_link("set", iface, "up");
        spin_pair(cy_a, cy_b, 100U);
        TEST_ASSERT_EQUAL_size_t(0U, canard->tx.queue_size); // Sent, but may be lost if the other node recovers later.
        const uint64_t before = cy_arrival_count(sub);
        TEST_ASSERT_EQUAL_INT(CY_OK, cy_publish(pub, cy_now(cy_a) + 1000000, msg));
        spin_pair(cy_a, cy_b, 50U);
        TEST_ASSERT_EQUAL_UINT64(before + 1U, cy_arrival_count(sub));
        ip_link("del", decoy, "");
    }

    cy_future_destroy(sub);
    cy_unadvertise(pub);
    spin_pair(cy_a, cy_b, 1U);
    cy_destroy(cy_a);
    cy_destroy(cy_b);
    cy_can_socketcan_destroy(platform_a);
    cy_can_socketcan_destroy(platform_b);
    ip_link("del", spare, "");
}

// All frames that are waiting in the queue of the socket must be processed, otherwise it eventually overflows.
static void test_api_can_socketcan_e2e_spin_once_drains_queue(void)
{
    const char*          iface      = iface_name_buffer();
    cy_platform_t* const platform_a = cy_can_socketcan_new(1U, &iface, 1000U);
    cy_platform_t* const platform_b = cy_can_socketcan_new(1U, &iface, 1000U);
    TEST_ASSERT_NOT_NULL(platform_a);
    TEST_ASSERT_NOT_NULL(platform_b);
    cy_t* const cy_a = cy_new(platform_a, cy_str("drain_a"), cy_str(""));
    cy_t* const cy_b = cy_new(platform_b, cy_str("drain_b"), cy_str(""));
    TEST_ASSERT_NOT_NULL(cy_a);
    TEST_ASSERT_NOT_NULL(cy_b);
    cy_publisher_t* const pub = cy_advertise(cy_a, cy_str("500#500"));
    cy_future_t* const    sub = cy_subscribe(cy_b, cy_str("500#500"), 64U);
    TEST_ASSERT_NOT_NULL(pub);
    TEST_ASSERT_NOT_NULL(sub);
    spin_pair(cy_a, cy_b, 100U);

    for (size_t i = 0U; i < 20U; i++) {
        TEST_ASSERT_EQUAL_INT(
          CY_OK, cy_publish(pub, cy_now(cy_a) + 1000000, (cy_bytes_t){ .size = 0U, .data = "", .next = NULL }));
    }
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_until(cy_a, cy_now(cy_a) + 10000));
    TEST_ASSERT_EQUAL_UINT64(0U, cy_arrival_count(sub));
    TEST_ASSERT_EQUAL_INT(CY_OK, cy_spin_once(cy_b));
    TEST_ASSERT_EQUAL_UINT64(20U, cy_arrival_count(sub));

    cy_future_destroy(sub);
    cy_unadvertise(pub);
    spin_pair(cy_a, cy_b, 1U);
    cy_destroy(cy_a);
    cy_destroy(cy_b);
    cy_can_socketcan_destroy(platform_a);
    cy_can_socketcan_destroy(platform_b);
}

int main(void)
{
    int result = 0;
    result     = provision_vcan_interface(iface_name_buffer(), sizeof(iface_name_buffer()[0]) * 16U);
    if (result != 0) {
        return result;
    }

    UNITY_BEGIN();
    RUN_TEST(test_api_can_socketcan_e2e_smoke);
    RUN_TEST(test_api_can_socketcan_e2e_gossip_classic_vxcan);
    RUN_TEST(test_api_can_socketcan_e2e_interface_down);
    RUN_TEST(test_api_can_socketcan_e2e_interface_removed);
    RUN_TEST(test_api_can_socketcan_e2e_spin_once_drains_queue);
    result = UNITY_END();

    destroy_vcan_interface(iface_name_buffer());
    return result;
}
