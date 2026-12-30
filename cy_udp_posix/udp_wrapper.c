// This software is distributed under the terms of the MIT License.
// Copyright (C) OpenCyphal Development Team  <opencyphal.org>
// Copyright Amazon.com Inc. or its affiliates.
// SPDX-License-Identifier: MIT
// Author: Pavel Kirienko <pavel@opencyphal.org>

// Feature test macros must come before any system headers.
#ifndef _GNU_SOURCE // NOLINT(*-reserved-identifier,*-dcl37-c,*-dcl51-cpp)
#define _GNU_SOURCE // NOLINT(*-reserved-identifier,*-dcl37-c,*-dcl51-cpp)
#endif
#ifndef _POSIX_C_SOURCE         // NOLINT(*-reserved-identifier,*-dcl37-c,*-dcl51-cpp)
#define _POSIX_C_SOURCE 200809L // NOLINT(*-reserved-identifier,*-dcl37-c,*-dcl51-cpp)
#endif
#ifndef _DEFAULT_SOURCE // NOLINT(*-reserved-identifier,*-dcl37-c,*-dcl51-cpp)
#define _DEFAULT_SOURCE // NOLINT(*-reserved-identifier,*-dcl37-c,*-dcl51-cpp)
#endif
#ifndef _DARWIN_C_SOURCE // NOLINT(*-reserved-identifier,*-dcl37-c,*-dcl51-cpp)
#define _DARWIN_C_SOURCE // NOLINT(*-reserved-identifier,*-dcl37-c,*-dcl51-cpp)
#endif

#include "udp_wrapper.h"

#include <fcntl.h>
#include <arpa/inet.h>
#include <sys/socket.h>
#include <ifaddrs.h>
#include <net/if.h>
#include <unistd.h>
#include <poll.h>
#include <errno.h>
#include <limits.h>
#include <string.h>
#include <time.h>

// This is the value recommended by the Cyphal/UDP specification.
#define OVERRIDE_TTL 16

// RFC 2474.
#define DSCP_MAX 63

#ifndef __APPLE__
typedef struct
{
    unsigned ipi_ifindex;  // incoming ifindex
    uint32_t ipi_spec_dst; // local destination address
    uint32_t ipi_addr;     // header source address
} udp_wrapper_pktinfo_t;
#else
typedef struct in_pktinfo udp_wrapper_pktinfo_t;
#endif

static bool is_multicast(const uint32_t address)
{
    return (address & 0xF0000000UL) == 0xE0000000UL; // NOLINT(*-magic-numbers)
}

// Zero on error, otherwise the interface index. Zero is not a valid interface index.
static size_t get_local_iface_index(const uint32_t local_iface_address)
{
    const uint32_t  addr_be = htonl(local_iface_address);
    struct ifaddrs* ifa     = NULL;
    size_t          idx     = 0;
    if (getifaddrs(&ifa) == 0) {
        for (const struct ifaddrs* it = ifa; it; it = it->ifa_next) {
            if (it->ifa_addr && it->ifa_addr->sa_family == AF_INET) {
                const struct sockaddr_in* const sa = (struct sockaddr_in*)it->ifa_addr;
                if (sa->sin_addr.s_addr == addr_be) {
                    idx = if_nametoindex(it->ifa_name);
                    break;
                }
            }
        }
        freeifaddrs(ifa);
    }
    return idx;
}

udp_wrapper_t udp_wrapper_new(void) { return (udp_wrapper_t){ .fd = -1 }; }

bool udp_wrapper_is_open(const udp_wrapper_t* const self) { return self->fd >= 0; }

int16_t udp_wrapper_open_unicast(udp_wrapper_t* const self,
                                 const uint32_t       local_iface_address,
                                 uint16_t* const      out_local_port)
{
    int16_t res = -EINVAL;
    if ((self != NULL) && (local_iface_address > 0)) {
        memset(self, 0, sizeof(*self));
        const int one     = 1;
        self->iface_index = get_local_iface_index(local_iface_address);
        if (self->iface_index == 0) {
            self->fd = -1;
            return -ENODEV;
        }
        self->fd                      = socket(AF_INET, SOCK_DGRAM, IPPROTO_UDP);
        const uint32_t local_iface_be = htonl(local_iface_address);
        const int      ttl            = OVERRIDE_TTL;
        bool           ok             = self->fd >= 0;
        //
        ok = ok && bind(self->fd,
                        (struct sockaddr*)&(struct sockaddr_in){
                          .sin_family = AF_INET,
                          .sin_addr   = { local_iface_be },
                          .sin_port   = 0,
                        },
                        sizeof(struct sockaddr_in)) == 0;
        if (ok && (out_local_port != NULL)) {
            struct sockaddr_in sa = { 0 };
            socklen_t          al = sizeof(sa);
            ok                    = getsockname(self->fd, (struct sockaddr*)&sa, &al) == 0;
            *out_local_port       = ntohs(sa.sin_port);
        }
        ok = ok && fcntl(self->fd, F_SETFL, O_NONBLOCK) == 0;
        // Request extended metadata on rx.
        ok = ok && (setsockopt(self->fd, IPPROTO_IP, IP_PKTINFO, &one, sizeof(one)) == 0);
        ok = ok && setsockopt(self->fd, IPPROTO_IP, IP_MULTICAST_TTL, &ttl, sizeof(ttl)) == 0;
        // Specify the egress interface for multicast traffic.
        ok = ok && setsockopt(self->fd, IPPROTO_IP, IP_MULTICAST_IF, &local_iface_be, sizeof(local_iface_be)) == 0;
        if (ok) {
            res = 0;
        } else {
            res = (int16_t)-((errno != 0) ? errno : EIO);
            (void)close(self->fd);
            self->fd = -1;
        }
    }
    return res;
}

int16_t udp_wrapper_open_multicast(udp_wrapper_t* const self,
                                   const uint32_t       local_iface_address,
                                   const uint32_t       multicast_group,
                                   const uint16_t       remote_port)
{
    int16_t res = -EINVAL;
    if ((self != NULL) && (local_iface_address > 0) && is_multicast(multicast_group) && (remote_port > 0)) {
        memset(self, 0, sizeof(*self));
        const int one     = 1;
        self->iface_index = get_local_iface_index(local_iface_address);
        if (self->iface_index == 0) {
            self->fd = -1;
            return -ENODEV;
        }
        self->fd = socket(AF_INET, SOCK_DGRAM, IPPROTO_UDP);
        bool ok  = self->fd >= 0;
        // Set non-blocking mode.
        ok = ok && (fcntl(self->fd, F_SETFL, O_NONBLOCK) == 0);
        // Allow other applications to use the same Cyphal port as well. This must be done before binding.
        // Failure to do so will make it impossible to run more than one Cyphal/UDP node on the same host.
        ok = ok && (setsockopt(self->fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one)) == 0);
#ifdef SO_REUSEPORT // Linux
        ok = ok && (setsockopt(self->fd, SOL_SOCKET, SO_REUSEPORT, &one, sizeof(one)) == 0);
#endif
        // Request extended metadata on rx so that we could only accept traffic from our own iface.
        ok = ok && (setsockopt(self->fd, IPPROTO_IP, IP_PKTINFO, &one, sizeof(one)) == 0);
        // Binding to the multicast group address is necessary on GNU/Linux: https://habr.com/ru/post/141021/
        // Binding to a multicast address is not allowed on Windows, and it is not necessary there;
        // instead, one should bind to INADDR_ANY with the specific port.
        const struct sockaddr_in bind_addr = {
            .sin_family = AF_INET,
#ifdef _WIN32
            .sin_addr = { .s_addr = INADDR_ANY },
#else
            .sin_addr = { .s_addr = htonl(multicast_group) },
#endif
            .sin_port = htons(remote_port),
        };
        ok = ok && (bind(self->fd, (struct sockaddr*)&bind_addr, sizeof(bind_addr)) == 0);
        // INADDR_ANY in IP_ADD_MEMBERSHIP doesn't actually mean "any", it means "choose one automatically";
        // see https://tldp.org/HOWTO/Multicast-HOWTO-6.html. This is why we have to specify the interface explicitly.
        // This is needed to inform the networking stack of which local interface to use for IGMP membership reports.
        const struct in_addr tuple[2] = { { .s_addr = htonl(multicast_group) },
                                          { .s_addr = htonl(local_iface_address) } };
        ok = ok && (setsockopt(self->fd, IPPROTO_IP, IP_ADD_MEMBERSHIP, &tuple[0], sizeof(tuple)) == 0);
        if (ok) {
            res = 0;
        } else {
            res = (int16_t)-((errno != 0) ? errno : EIO);
            (void)close(self->fd);
            self->fd = -1;
        }
    }
    return res;
}

void udp_wrapper_close(udp_wrapper_t* const self)
{
    if ((self != NULL) && (self->fd >= 0)) {
        (void)close(self->fd);
        memset(self, 0, sizeof(*self));
        self->fd = -1;
    }
}

// ReSharper disable once CppParameterMayBeConstPtrOrRef
int16_t udp_wrapper_send(udp_wrapper_t* const self,
                         const uint32_t       remote_address,
                         const uint16_t       remote_port,
                         const uint8_t        dscp,
                         const size_t         payload_size,
                         const void* const    payload)
{
    int16_t res = -EINVAL;
    if ((self != NULL) && (self->fd >= 0) && (remote_address > 0) && (remote_port > 0) && (payload != NULL) &&
        (dscp <= DSCP_MAX)) {
        const int dscp_int = dscp << 2U; // The 2 least significant bits are used for the ECN field.
        (void)setsockopt(self->fd, IPPROTO_IP, IP_TOS, &dscp_int, sizeof(dscp_int)); // Best effort.
        const ssize_t send_result = sendto(
          self->fd,
          payload,
          payload_size,
          MSG_DONTWAIT,
          (struct sockaddr*)&(struct sockaddr_in){
            .sin_family = AF_INET, .sin_addr = { .s_addr = htonl(remote_address) }, .sin_port = htons(remote_port) },
          sizeof(struct sockaddr_in));
        if (send_result >= 0) {
            res = (send_result == (ssize_t)payload_size) ? 1 : -EIO;
        } else if ((errno == EAGAIN) || (errno == EWOULDBLOCK)) {
            res = 0;
        } else {
            res = (int16_t)-errno;
        }
    }
    return res;
}

// ReSharper disable once CppParameterMayBeConstPtrOrRef
int16_t udp_wrapper_receive(udp_wrapper_t* const self,
                            size_t* const        inout_payload_size,
                            void* const          out_payload,
                            uint32_t* const      out_src_address,
                            uint16_t* const      out_src_port)
{
    int16_t res = -EINVAL;
    if ((self != NULL) && (self->fd >= 0) && (inout_payload_size != NULL) && (out_payload != NULL)) {
        struct sockaddr_in src = { 0 };
        struct iovec       iov = { .iov_base = out_payload, .iov_len = *inout_payload_size };
        char               cbuf[CMSG_SPACE(sizeof(udp_wrapper_pktinfo_t))];
        struct msghdr      msg = { .msg_name       = &src,
                                   .msg_namelen    = sizeof(src),
                                   .msg_iov        = &iov,
                                   .msg_iovlen     = 1,
                                   .msg_control    = cbuf,
                                   .msg_controllen = sizeof(cbuf) };
        const ssize_t      n   = recvmsg(self->fd, &msg, MSG_DONTWAIT);
        if (n >= 0) {
            if (out_src_address != NULL) {
                *out_src_address = ntohl(src.sin_addr.s_addr);
            }
            if (out_src_port != NULL) {
                *out_src_port = ntohs(src.sin_port);
            }
            // locate IP_PKTINFO
            const udp_wrapper_pktinfo_t* pi = NULL;
            for (struct cmsghdr* c = CMSG_FIRSTHDR(&msg); c; c = CMSG_NXTHDR(&msg, c)) {
                if (c->cmsg_level == IPPROTO_IP && c->cmsg_type == IP_PKTINFO) {
                    pi = (udp_wrapper_pktinfo_t*)CMSG_DATA(c);
                    break;
                }
            }
            if (pi == NULL) {
                res = -EIO;
            } else if (((size_t)pi->ipi_ifindex) != self->iface_index) { // NOLINT(*-branch-clone)
                res = 0; // wrong iface -- ignore; relevant for multicast sockets only
            } else {
                *inout_payload_size = (size_t)n;
                res                 = 1;
            }
        } else if ((errno == EAGAIN) || (errno == EWOULDBLOCK)) {
            res = 0;
        } else {
            res = (int16_t)-errno;
        }
    }
    return res;
}

int16_t udp_wrapper_wait(const int64_t         timeout_us,
                         const size_t          tx_count,
                         udp_wrapper_t** const tx,
                         const size_t          rx_count,
                         udp_wrapper_t** const rx)
{
    int16_t      res         = -EINVAL;
    const size_t total_count = tx_count + rx_count;
    // IEEE Std 1003.1 requires:
    //
    //  The implementation shall support one or more programming environments in which the width of nfds_t is
    //  no greater than the width of type long.
    //
    // Per C99, the minimum size of "long" is 32 bits, hence we compare against INT32_MAX.
    // OPEN_MAX is not used because it is not guaranteed to be defined nor the limit has to be static.
    if ((tx != NULL) && (rx != NULL) && (total_count > 0) && (total_count <= INT32_MAX)) {
        struct pollfd fds[total_count]; // Violates MISRA-C:2012 Rule 18.8; replace with a fixed limit.
        {
            size_t idx = 0;
            for (; idx < tx_count; idx++) {
                fds[idx].fd      = tx[idx]->fd;
                fds[idx].events  = POLLOUT;
                fds[idx].revents = 0;
            }
            for (; idx < tx_count + rx_count; idx++) {
                fds[idx].fd      = rx[idx - tx_count]->fd;
                fds[idx].events  = POLLIN;
                fds[idx].revents = 0;
            }
        }
        const int64_t timeout_max_us = INT_MAX * 1000LL;
        const int64_t timeout        = (timeout_us < timeout_max_us) ? timeout_us : timeout_max_us;
#ifdef __linux__
        const struct timespec ts          = { .tv_sec  = (time_t)(timeout / 1000000LL),
                                              .tv_nsec = (long)(timeout % 1000000LL) * 1000L };
        int                   poll_result = ppoll(fds, (nfds_t)total_count, &ts, NULL);
#else
        // Rounding down would cause a busy loop during the last fraction of a millisecond before the deadline.
        int poll_result = poll(fds, (nfds_t)total_count, (int)((timeout + 999) / 1000));
#endif
        const int poll_errno = (poll_result < 0) ? errno : 0;
        if ((poll_result < 0) && (poll_errno == EINTR)) {
            poll_result = 0;
        }
        if (poll_result >= 0) {
            res        = 0;
            size_t idx = 0;
            for (; idx < tx_count; idx++) {
                if ((fds[idx].revents & POLLOUT) == 0) { // NOLINT(*-signed-bitwise)
                    tx[idx] = NULL;
                }
            }
            for (; idx < tx_count + rx_count; idx++) {
                if ((fds[idx].revents & POLLIN) == 0) { // NOLINT(*-signed-bitwise)
                    rx[idx - tx_count] = NULL;
                }
            }
        } else {
            res = (int16_t)-poll_errno;
        }
    }
    return res;
}

uint32_t udp_wrapper_parse_iface_address(const char* const address)
{
    uint32_t out = 0;
    if (address != NULL) {
        struct in_addr addr;
        if (inet_pton(AF_INET, address, &addr) == 1) {
            out = ntohl(addr.s_addr);
        }
    }
    return out;
}

int16_t udp_wrapper_get_default_ifaces(const size_t iface_max, uint32_t out_iface_address[])
{
    if (iface_max == 0) {
        return 0;
    }
    for (size_t i = 0; i < iface_max; i++) {
        out_iface_address[i] = 0;
    }
    // Here we're using a very simple implementation that only picks a single best outgoing interface.
    // It is possible to extend it such that multiple interfaces are returned.
    const int fd = socket(AF_INET, SOCK_DGRAM, 0);
    if (fd < 0) {
        return -EIO;
    }
    struct sockaddr_in dst = { .sin_family = AF_INET, .sin_port = htons(80) };
    inet_pton(AF_INET, "1.1.1.1", &dst.sin_addr);
    if (connect(fd, (struct sockaddr*)&dst, sizeof(dst)) != 0) {
        (void)close(fd);
        return -ENETUNREACH;
    }
    struct sockaddr_in src = { 0 };
    socklen_t          len = sizeof(src);
    if (getsockname(fd, (struct sockaddr*)&src, &len) != 0) {
        (void)close(fd);
        return -EIO;
    }
    close(fd);
    out_iface_address[0] = ntohl(src.sin_addr.s_addr);
    return 1;
}
