//                            ____                   ______            __          __
//                           / __ `____  ___  ____  / ____/_  ______  / /_  ____  / /
//                          / / / / __ `/ _ `/ __ `/ /   / / / / __ `/ __ `/ __ `/ /
//                         / /_/ / /_/ /  __/ / / / /___/ /_/ / /_/ / / / / /_/ / /
//                         `____/ .___/`___/_/ /_/`____/`__, / .___/_/ /_/`__,_/_/
//                             /_/                     /____/_/
//
// Copyright (c) Pavel Kirienko <pavel@opencyphal.org>

// Feature test macros must come before any system headers.
// NOLINTBEGIN(bugprone-reserved-identifier)
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
// NOLINTEND(bugprone-reserved-identifier)

#include "cy_can_socketcan.h"
#include <cy_platform.h>
#include <canard.h>

#define RAPIDHASH_COMPACT
#include <rapidhash.h>

#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <fcntl.h>
#include <time.h>
#include <poll.h>

#include <sys/socket.h>
#include <sys/ioctl.h>
#include <net/if.h>
#include <linux/can.h>
#include <linux/can/raw.h>

typedef struct
{
    int           sock_fd[CANARD_IFACE_COUNT];
    uint_least8_t iface_count;
    bool          fd_capable;
} socketcan_t;

#define TX_RETRY_INTERVAL_us 500LL

static const size_t socketcan_filter_count = 511U;

static cy_us_t socketcan_now(void)
{
    struct timespec ts;
    (void)clock_gettime(CLOCK_MONOTONIC, &ts);
    return ((cy_us_t)ts.tv_sec * 1000000LL) + (cy_us_t)(ts.tv_nsec / 1000L);
}

// =====================================================================================================================
// VTABLE IMPLEMENTATION

static bool v_tx_classic(void* const         user,
                         const canard_us_t   deadline,
                         const uint_least8_t iface_index,
                         const uint32_t      can_id,
                         const void* const   data,
                         const uint_least8_t len)
{
    const socketcan_t* const self = (const socketcan_t*)user;
    (void)deadline;
    CY_ASSERT(iface_index < self->iface_count);
    struct can_frame frame = { .can_id = can_id | CAN_EFF_FLAG, .can_dlc = len };
    if ((data != NULL) && (len > 0)) {
        (void)memcpy(frame.data, data, (len <= 8) ? len : 8);
    }
    const ssize_t res = write(self->sock_fd[iface_index], &frame, sizeof(frame));
    return res == (ssize_t)sizeof(frame);
}

static bool v_tx_fd(void* const         user,
                    const canard_us_t   deadline,
                    const uint_least8_t iface_index,
                    const uint32_t      can_id,
                    const void* const   data,
                    const uint_least8_t len)
{
    const socketcan_t* const self = (const socketcan_t*)user;
    (void)deadline;
    CY_ASSERT(iface_index < self->iface_count);
    struct canfd_frame frame = { .can_id = can_id | CAN_EFF_FLAG, .len = len, .flags = CANFD_FDF };
    if ((data != NULL) && (len > 0)) {
        (void)memcpy(frame.data, data, (len <= 64) ? len : 64);
    }
    const ssize_t res = write(self->sock_fd[iface_index], &frame, sizeof(frame));
    return res == (ssize_t)sizeof(frame);
}

static bool v_rx(void* const         user,
                 cy_can_rx_t* const  out_frame,
                 const cy_us_t       deadline,
                 const uint_least8_t tx_pending_iface_bitmap)
{
    socketcan_t* const self = (socketcan_t*)user;
    struct pollfd      fds[CANARD_IFACE_COUNT];
    for (uint_least8_t i = 0; i < self->iface_count; i++) {
        fds[i].fd      = self->sock_fd[i];
        fds[i].events  = POLLIN;
        fds[i].revents = 0;
    }
    const cy_us_t now     = socketcan_now();
    cy_us_t       timeout = (deadline > now) ? (deadline - now) : 0;
    // If anything is pending, then the last attempt to transmit it has just failed. We cannot wait for POLLOUT because
    // the socket is reported as writable even if the interface is down or its queue is full.
    if ((tx_pending_iface_bitmap != 0) && (timeout > TX_RETRY_INTERVAL_us)) {
        timeout = TX_RETRY_INTERVAL_us;
    }
    const struct timespec ts  = { .tv_sec  = (time_t)(timeout / 1000000LL),
                                  .tv_nsec = (long)(timeout % 1000000LL) * 1000L };
    const int             ret = ppoll(fds, self->iface_count, &ts, NULL);
    if (ret <= 0) {
        return false;
    }
    for (uint_least8_t i = 0; i < self->iface_count; i++) {
        if ((fds[i].revents & (POLLIN | POLLERR)) == 0) { // NOLINT(*-signed-bitwise)
            continue; // If there is an error, it must be read to clear it, otherwise the next poll does not block.
        }
        out_frame->iface_index = i;
        out_frame->timestamp   = socketcan_now(); // embedded systems would typically sample the hardware clock
        if (self->fd_capable) {
            struct canfd_frame frame;
            const ssize_t      n = read(self->sock_fd[i], &frame, sizeof(frame));
            if (n < (ssize_t)sizeof(struct can_frame)) {
                continue;
            }
            out_frame->can_id = frame.can_id & CAN_EFF_MASK;
            out_frame->fd     = ((size_t)n == sizeof(struct canfd_frame));
            out_frame->len    = out_frame->fd ? frame.len : ((struct can_frame*)&frame)->can_dlc;
            if (out_frame->len > 64) {
                out_frame->len = 64;
            }
            (void)memcpy(out_frame->data, frame.data, out_frame->len);
        } else {
            struct can_frame frame;
            const ssize_t    n = read(self->sock_fd[i], &frame, sizeof(frame));
            if (n < (ssize_t)sizeof(frame)) {
                continue;
            }
            out_frame->can_id = frame.can_id & CAN_EFF_MASK;
            out_frame->fd     = false;
            out_frame->len    = frame.can_dlc;
            if (out_frame->len > 8) {
                out_frame->len = 8;
            }
            (void)memcpy(out_frame->data, frame.data, out_frame->len);
        }
        return true;
    }
    return false;
}

static bool v_filter(void* const user, const size_t filter_count, const canard_filter_t* const filters)
{
    const socketcan_t* const self  = (const socketcan_t*)user;
    const struct can_filter  empty = { 0 };
    struct can_filter*       raw   = NULL;
    if ((filter_count > 0U) && (filters == NULL)) {
        return false;
    }
    if (filter_count > 0U) {
        raw = (struct can_filter*)calloc(filter_count, sizeof(struct can_filter));
        if (raw == NULL) {
            return false;
        }
        for (size_t i = 0; i < filter_count; i++) {
            raw[i].can_id   = CAN_EFF_FLAG | (filters[i].extended_can_id & CAN_EFF_MASK);
            raw[i].can_mask = CAN_EFF_FLAG | CAN_RTR_FLAG | (filters[i].extended_mask & CAN_EFF_MASK);
        }
    }
    const void* const optval = (filter_count > 0U) ? (const void*)raw : (const void*)&empty;
    bool              ok     = true;
    for (uint_least8_t i = 0; i < self->iface_count; i++) {
        if (setsockopt(self->sock_fd[i],
                       SOL_CAN_RAW,
                       CAN_RAW_FILTER,
                       optval,
                       (socklen_t)(filter_count * sizeof(struct can_filter))) < 0) {
            ok = false;
            break;
        }
    }
    free(raw);
    return ok;
}

static cy_us_t v_now(void* const user)
{
    (void)user;
    return socketcan_now();
}

static void* v_realloc(void* const user, void* const ptr, const size_t size)
{
    (void)user;
    if (size > 0) {
        return realloc(ptr, size);
    }
    free(ptr);
    return NULL;
}

static const cy_can_vtable_t socketcan_vtable_fd      = { .tx_classic = v_tx_classic,
                                                          .tx_fd      = v_tx_fd,
                                                          .rx         = v_rx,
                                                          .filter     = v_filter,
                                                          .now        = v_now,
                                                          .realloc    = v_realloc };
static const cy_can_vtable_t socketcan_vtable_classic = { .tx_classic = v_tx_classic,
                                                          .tx_fd      = NULL, // No FD support.
                                                          .rx         = v_rx,
                                                          .filter     = v_filter,
                                                          .now        = v_now,
                                                          .realloc    = v_realloc };

static bool socketcan_iface_is_fd_capable(const int sock, const char* const iface_name)
{
    CY_ASSERT(sock >= 0);
    CY_ASSERT(iface_name != NULL);
    struct ifreq ifr;
    (void)memset(&ifr, 0, sizeof(ifr));
    (void)strncpy(ifr.ifr_name, iface_name, sizeof(ifr.ifr_name) - 1);
    if (ioctl(sock, SIOCGIFMTU, &ifr) < 0) {
        return false;
    }
    return ifr.ifr_mtu >= (int)CANFD_MTU;
}

static bool socketcan_set_fd_frames(const socketcan_t* const self, const bool enable)
{
    CY_ASSERT(self != NULL);
    const int value = enable ? 1 : 0;
    for (uint_least8_t i = 0; i < self->iface_count; i++) {
        if (setsockopt(self->sock_fd[i], SOL_CAN_RAW, CAN_RAW_FD_FRAMES, &value, sizeof(value)) < 0) {
            return false;
        }
    }
    return true;
}

// =====================================================================================================================
// PUBLIC API

cy_platform_t* cy_can_socketcan_new(const uint_least8_t iface_count,
                                    const char* const   iface_names[],
                                    const size_t        tx_queue_capacity)
{
    if ((iface_count == 0) || (iface_count > CANARD_IFACE_COUNT) || (iface_names == NULL)) {
        return NULL;
    }
    socketcan_t* const self = (socketcan_t*)calloc(1, sizeof(socketcan_t));
    if (self == NULL) {
        return NULL;
    }
    self->iface_count = iface_count;
    self->fd_capable  = true; // Assume FD until proven otherwise.
    for (uint_least8_t i = 0; i < CANARD_IFACE_COUNT; i++) {
        self->sock_fd[i] = -1;
    }

    // Seed the PRNG from all available entropy sources.
    uint64_t prng_seed = 0;
    {
        const int     fd   = open("/dev/urandom", O_RDONLY);
        const ssize_t drop = read(fd, &prng_seed, sizeof(prng_seed));
        (void)drop;
        (void)close(fd);
    }
    prng_seed ^= (uint64_t)socketcan_now();
    prng_seed ^= (uint64_t)time(NULL);

    // Set up the sockets.
    for (uint_least8_t i = 0; i < iface_count; i++) {
        const int sock = socket(PF_CAN, SOCK_RAW, CAN_RAW);
        if (sock < 0) {
            goto fail;
        }
        self->sock_fd[i] = sock;
        // Bind to the named interface.
        struct ifreq ifr;
        (void)memset(&ifr, 0, sizeof(ifr));
        (void)strncpy(ifr.ifr_name, iface_names[i], sizeof(ifr.ifr_name) - 1);
        if (ioctl(sock, SIOCGIFINDEX, &ifr) < 0) {
            goto fail;
        }
        struct sockaddr_can addr;
        (void)memset(&addr, 0, sizeof(addr));
        addr.can_family  = AF_CAN;
        addr.can_ifindex = ifr.ifr_ifindex;
        if (bind(sock, (struct sockaddr*)&addr, sizeof(addr)) < 0) {
            goto fail;
        }
        // Linux reports CAN FD support per interface via MTU. Socket-level CAN_RAW_FD_FRAMES is not enough because
        // classic-CAN interfaces may still accept the option while rejecting FD frames at transmission time.
        if (!socketcan_iface_is_fd_capable(sock, iface_names[i])) {
            self->fd_capable = false;
        }
        // Non-blocking mode.
        {
            const int flags = fcntl(sock, F_GETFL, 0);
            if (flags >= 0) {
                (void)fcntl(sock, F_SETFL, flags | O_NONBLOCK); // NOLINT(*-signed-bitwise)
            }
        }
    }

    if (self->fd_capable && !socketcan_set_fd_frames(self, true)) {
        self->fd_capable = false;
        (void)socketcan_set_fd_frames(self, false);
    }

    cy_platform_t* const result = cy_can_new(iface_count, //
                                             tx_queue_capacity,
                                             socketcan_filter_count,
                                             prng_seed,
                                             self->fd_capable ? &socketcan_vtable_fd : &socketcan_vtable_classic,
                                             self);
    if (result == NULL) {
        goto fail;
    }
    return result;

fail:
    for (uint_least8_t i = 0; i < CANARD_IFACE_COUNT; i++) {
        if (self->sock_fd[i] >= 0) {
            (void)close(self->sock_fd[i]);
        }
    }
    free(self);
    return NULL;
}

void cy_can_socketcan_destroy(cy_platform_t* const base)
{
    if (base == NULL) {
        return;
    }
    socketcan_t* const self = (socketcan_t*)cy_can_user(base);
    cy_can_destroy(base);
    for (uint_least8_t i = 0; i < CANARD_IFACE_COUNT; i++) {
        if (self->sock_fd[i] >= 0) {
            (void)close(self->sock_fd[i]);
        }
    }
    free(self);
}
