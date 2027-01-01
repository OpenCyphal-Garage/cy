//                            ____                   ______            __          __
//                           / __ `____  ___  ____  / ____/_  ______  / /_  ____  / /
//                          / / / / __ `/ _ `/ __ `/ /   / / / / __ `/ __ `/ __ `/ /
//                         / /_/ / /_/ /  __/ / / / /___/ /_/ / /_/ / / / / /_/ / /
//                         `____/ .___/`___/_/ /_/`____/`__, / .___/_/ /_/`__,_/_/
//                             /_/                     /____/_/
//
// Copyright (c) Pavel Kirienko <pavel@opencyphal.org>

#include "cy_can.h"
#include <cy_platform.h>

#define RAPIDHASH_COMPACT
#include <rapidhash.h>

#include <assert.h>
#include <string.h>

#if __STDC_VERSION__ < 201112L
#define static_assert(x, ...) typedef char _sa_gl(_sa_, __LINE__)[(x) ? 1 : -1]
#define _sa_gl(a, b)          _sa_gl2(a, b)
#define _sa_gl2(a, b)         a##b
#endif

/// The Cy session-layer header is fixed at 24 bytes. Must agree with cy.c.
#define HEADER_BYTES 24U

/// Service-ID reserved for v1.1 unicast transfers over Cyphal/CAN.
#define UNICAST_SERVICE_ID 511U

/// Compatibility mode: added to the node-ID to obtain the remote-ID of the messages without a header, see cy_can.h.
#define REMOTE_ID_HEADERLESS 256U

#ifndef CY_CAN_NONBLOCKING_SPIN_LIMIT
#define CY_CAN_NONBLOCKING_SPIN_LIMIT 100
#endif
#if (CY_CAN_NONBLOCKING_SPIN_LIMIT < 1) || (CY_CAN_NONBLOCKING_SPIN_LIMIT > SIZE_MAX)
#error "Invalid CY_CAN_NONBLOCKING_SPIN_LIMIT"
#endif

/// Default extent for incoming unicast messages; will grow as needed. Chosen rather arbitrarily.
#define UNICAST_EXTENT_INITIAL (CANARD_MTU_CAN_FD - 1U)

typedef struct
{
    cy_lane_t       lane;
    uint32_t        subject_id;
    bool            has_subject_id;
    cy_message_ts_t message;
} pending_v1_t;

typedef struct
{
    cy_can_v0_subscription_t* subscription;
    canard_us_t               timestamp;
    canard_prio_t             priority;
    uint_least8_t             source_node_id;
    uint_least8_t             transfer_id;
    canard_payload_t          payload;
    uint_least8_t             single_frame_data[CANARD_MTU_CAN_FD];
} pending_v0_t;

typedef struct
{
    cy_platform_t base; // Must be first (upcast pattern).
    uint64_t      prng_state;
    uint_least8_t iface_count;

    canard_t canard;

    canard_subscription_t unicast_sub; // Service-ID 511 for unicast.

    // Per-remote unicast transfer-ID counters (one per possible CAN node-ID).
    uint_least8_t unicast_tid[CANARD_NODE_ID_CAPACITY];

    struct subject_reader_t* tombstone_head; // Deferred destruction list to avoid reentrancy issues.
    struct subject_reader_t* tombstone_tail;

    uint64_t oom_count; // cy_can-level OOM (message wrapper allocation failures, etc.).

    pending_v1_t* pending_v1;
    pending_v0_t* pending_v0;

    const cy_can_vtable_t* vtable;
    void*                  user;
} cy_can_t;

typedef struct subject_writer_t
{
    cy_subject_writer_t base;
    uint_least8_t       next_tid_13b;
    uint_least8_t       next_tid_16b;
} subject_writer_t;

typedef struct subject_reader_t
{
    cy_subject_reader_t      base;
    canard_subscription_t    sub_16b;
    cy_can_t*                owner;
    struct subject_reader_t* prev_tombstone;
    struct subject_reader_t* next_tombstone;
} subject_reader_t;

// The runtime type is determined as pinned=subject_id<=CY_SUBJECT_ID_PINNED_MAX.
typedef struct subject_reader_pinned_t
{
    subject_reader_t      base;
    canard_subscription_t sub_13b;
    uint64_t              phony_tag_baseline; // Random, like that of a real publisher.
    uint64_t              phony_seqno;
    uint_least8_t         phony_header[HEADER_BYTES]; // Precomputed for 13-bit reception.
} subject_reader_pinned_t;

static subject_reader_pinned_t* as_pinned(subject_reader_t* const self)
{
    return (self->base.subject_id <= CY_SUBJECT_ID_PINNED_MAX) ? (subject_reader_pinned_t*)self : NULL;
}

// =====================================================================================================================
// MEMORY BRIDGE

static void* can_mem_alloc(const canard_mem_t mem, const size_t size)
{
    cy_can_t* const self = (cy_can_t*)mem.context;
    return self->vtable->realloc(self->user, NULL, size);
}

static void can_mem_free(const canard_mem_t mem, const size_t size, void* const ptr)
{
    cy_can_t* const self = (cy_can_t*)mem.context;
    (void)size;
    if (ptr != NULL) {
        self->vtable->realloc(self->user, ptr, 0);
    }
}

static const canard_mem_vtable_t can_mem_vtable = { .free = can_mem_free, .alloc = can_mem_alloc };

static canard_mem_t make_mem(cy_can_t* const self)
{
    return (canard_mem_t){ .vtable = &can_mem_vtable, .context = self };
}

static canard_mem_set_t make_mem_set(cy_can_t* const self)
{
    const canard_mem_t m = make_mem(self);
    return (canard_mem_set_t){ .tx_transfer = m, .tx_frame = m, .rx_session = m, .rx_payload = m, .rx_filters = m };
}

// =====================================================================================================================
// SERIALIZATION HELPERS (little-endian, must match cy.c)

static void le_serialize_u32(uint_least8_t* const ptr, const uint32_t value)
{
    for (size_t i = 0; i < 4; i++) {
        ptr[i] = (uint_least8_t)((value >> (i * 8U)) & 0xFFU);
    }
}

static void le_serialize_u64(uint_least8_t* const ptr, const uint64_t value)
{
    for (size_t i = 0; i < 8; i++) {
        ptr[i] = (uint_least8_t)((value >> (i * 8U)) & 0xFFU);
    }
}

static uint_least8_t log2_floor(const uint64_t x)
{
    uint_least8_t out = 0;
    while ((x >> out) > 1U) {
        out++;
    }
    return out;
}

/// Portable decimal conversion for subject-ID -> topic name hash. Buffer must be at least 11 bytes.
static size_t uint_to_decimal(uint32_t value, char* const buf)
{
    char   tmp[11];
    size_t len = 0;
    do {
        tmp[len++] = (char)('0' + (char)(value % 10U));
        value /= 10U;
    } while (value > 0);
    for (size_t i = 0; i < len; i++) {
        buf[i] = tmp[len - 1U - i];
    }
    return len;
}

/// The topic hash imputed to a headerless Cyphal/CAN v1.0 (13-bit) subject: rapidhash of the subject-ID's
/// decimal spelling (the N#N compat idiom). TX (topic_is_compat_named) detects the idiom by it; RX
/// (build_phony_header) bakes it into the fabricated header. The two MUST agree, or pinned best-effort
/// traffic silently vanishes at the receiver -- so they share this single definition.
static uint64_t compat_topic_hash(const uint32_t subject_id)
{
    char         decimal[11];
    const size_t dlen = uint_to_decimal(subject_id, decimal);
    return rapidhash(decimal, dlen);
}

// =====================================================================================================================
// MESSAGE BUFFER
//
// The logical message is seg0[] (flex array, inline data) concatenated with seg1 (optional external data),
// with `skip` bytes removed from the front.
//
//  - 16-bit single-frame:  seg0 = [payload copy],         seg1 = NULL.   origin = NULL.
//  - 16-bit multi-frame:   seg0 = [] (empty),             seg1 = view.   origin = canard buffer.
//  - 13-bit single-frame:  seg0 = [phony hdr + payload],  seg1 = NULL.   origin = NULL.
//  - 13-bit multi-frame:   seg0 = [phony hdr],            seg1 = view.   origin = canard buffer.

typedef struct
{
    cy_message_t  base;
    cy_can_t*     owner;
    void*         origin; // Multi-frame payload buffer from canard (NULL for single-frame). Freed on destroy.
    const void*   seg1;   // Second segment: points into origin (NULL if single-segment).
    size_t        seg1_len;
    size_t        seg0_len; // Length of inline data in seg0[].
    size_t        skip;
    uint_least8_t seg0[]; // Flex array: inline data (phony header and/or single-frame payload).
} can_message_t;

static void v_message_skip(cy_message_t* const base, const size_t offset)
{
    can_message_t* const self  = (can_message_t*)base;
    const size_t         total = self->seg0_len + self->seg1_len;
    const size_t         avail = (total > self->skip) ? (total - self->skip) : 0;
    self->skip += (offset < avail) ? offset : avail;
}

static size_t v_message_read(const cy_message_t* const base, const size_t offset, const size_t size, void* const dest)
{
    const can_message_t* const self  = (const can_message_t*)base;
    const size_t               total = self->seg0_len + self->seg1_len;
    const size_t               start = self->skip + offset;
    if (start >= total) {
        return 0;
    }
    const size_t avail   = total - start;
    const size_t to_read = (size < avail) ? size : avail;
    size_t       done    = 0;
    size_t       pos     = start;
    char*        out     = (char*)dest;
    if (pos < self->seg0_len) {
        const size_t rem = self->seg0_len - pos;
        const size_t n   = ((to_read - done) < rem) ? (to_read - done) : rem;
        (void)memcpy(out, self->seg0 + pos, n);
        done += n;
        out += n;
        pos += n;
    }
    if ((done < to_read) && (self->seg1 != NULL)) {
        const size_t n = to_read - done;
        (void)memcpy(out, (const char*)self->seg1 + (pos - self->seg0_len), n);
        done += n;
    }
    return done;
}

static size_t v_message_size(const cy_message_t* const base)
{
    const can_message_t* const self  = (const can_message_t*)base;
    const size_t               total = self->seg0_len + self->seg1_len;
    return (total > self->skip) ? (total - self->skip) : 0;
}

static void v_message_destroy(cy_message_t* const base)
{
    can_message_t* const self = (can_message_t*)base;
    if (self->origin != NULL) {
        self->owner->vtable->realloc(self->owner->user, self->origin, 0);
    }
    self->owner->vtable->realloc(self->owner->user, self, 0);
}

static const cy_message_vtable_t message_vtable = { .skip    = v_message_skip,
                                                    .read    = v_message_read,
                                                    .size    = v_message_size,
                                                    .destroy = v_message_destroy };

/// Allocate a can_message_t with `inline_extra` bytes for the flex array seg0[].
static can_message_t* make_message(cy_can_t* const owner, const size_t inline_extra)
{
    can_message_t* const msg =
      (can_message_t*)owner->vtable->realloc(owner->user, NULL, sizeof(can_message_t) + inline_extra);
    if (msg != NULL) {
        (void)memset(msg, 0, sizeof(*msg));
        msg->base  = CY_MESSAGE_INIT(&message_vtable);
        msg->owner = owner;
    }
    return msg;
}

// =====================================================================================================================
// cy_bytes_t -> canard_bytes_chain_t ALIASING

static_assert(offsetof(canard_bytes_chain_t, bytes.size) == offsetof(cy_bytes_t, size), "");
static_assert(offsetof(canard_bytes_chain_t, bytes.data) == offsetof(cy_bytes_t, data), "");
static_assert(offsetof(canard_bytes_chain_t, next) == offsetof(cy_bytes_t, next), "");

static canard_bytes_chain_t cy_bytes_to_canard(const cy_bytes_t message)
{
    return (canard_bytes_chain_t){ .bytes = { .size = message.size, .data = message.data },
                                   .next  = (const canard_bytes_chain_t*)message.next };
}

// =====================================================================================================================
// CANARD VTABLE CALLBACKS

static canard_us_t v_canard_now(const canard_t* const self)
{
    const cy_can_t* const owner = (const cy_can_t*)self->user_context;
    return owner->vtable->now(owner->user);
}

static bool v_canard_tx(canard_t* const      self,
                        void* const          user_context,
                        const canard_us_t    deadline,
                        const uint_least8_t  iface_index,
                        const bool           fd,
                        const uint32_t       extended_can_id,
                        const canard_bytes_t can_data)
{
    cy_can_t* const     owner = (cy_can_t*)self->user_context;
    const uint_least8_t len   = (uint_least8_t)can_data.size;
    (void)user_context;
    CY_ASSERT(iface_index < owner->iface_count);
    if (fd && (owner->vtable->tx_fd != NULL)) {
        return owner->vtable->tx_fd(owner->user, deadline, iface_index, extended_can_id, can_data.data, len);
    }
    return owner->vtable->tx_classic(owner->user, deadline, iface_index, extended_can_id, can_data.data, len);
}

static bool v_canard_filter(canard_t* const self, const size_t filter_count, const canard_filter_t* const filters)
{
    cy_can_t* const owner = (cy_can_t*)self->user_context;
    CY_ASSERT((owner != NULL) && (owner->vtable != NULL) && (owner->vtable->filter != NULL));
    return owner->vtable->filter(owner->user, filter_count, filters);
}

static const canard_vtable_t canard_vtbl_no_filter = { .now = v_canard_now, .tx = v_canard_tx, .filter = NULL };
static const canard_vtable_t canard_vtbl_filter = { .now = v_canard_now, .tx = v_canard_tx, .filter = v_canard_filter };

// =====================================================================================================================
// SUBSCRIPTION CALLBACKS

// Remotes are identified by their node-ID because CAN provides nothing better. If a publisher changes its node-ID due
// to a collision, it becomes a new remote, so a retransmission of an already accepted message will be delivered again.
// If a client does so, the responses are sent to the new owner of its old node-ID, which will refuse them.
static cy_lane_t make_lane(const uint_least8_t source_node_id, const canard_prio_t priority)
{
    cy_lane_t lane;
    (void)memset(&lane, 0, sizeof(lane));
    lane.id           = source_node_id;
    lane.prio         = (cy_prio_t)priority;
    lane.ctx.state[0] = (unsigned char)source_node_id;
    return lane;
}

/// 16-bit subscription callback. Payload already contains the Cy session header.
static void v_on_msg_16b(canard_subscription_t* const self,
                         const canard_us_t            timestamp,
                         const canard_prio_t          priority,
                         const uint_least8_t          source_node_id,
                         const uint_least8_t          transfer_id,
                         const canard_payload_t       payload)
{
    (void)transfer_id;
    subject_reader_t* const reader = (subject_reader_t*)self->user_context;
    CY_ASSERT(reader != NULL);
    cy_can_t* const owner = reader->owner;
    CY_ASSERT(owner != NULL);
    pending_v1_t* const pending = owner->pending_v1;
    CY_ASSERT((pending != NULL) && (pending->message.content == NULL));
    const bool multiframe = (payload.origin.data != NULL);

    can_message_t* const msg = make_message(owner, multiframe ? 0 : payload.view.size);
    if (msg == NULL) {
        if (multiframe) {
            owner->vtable->realloc(owner->user, payload.origin.data, 0);
        }
        owner->oom_count++;
        CY_TRACE(owner->base.cy,
                 "RX OOM S%08jx size=%zu multiframe=%d",
                 (uintmax_t)reader->base.subject_id,
                 payload.view.size,
                 (int)multiframe);
        return;
    }
    if (multiframe) {
        msg->seg1     = payload.view.data;
        msg->seg1_len = payload.view.size;
        msg->origin   = payload.origin.data;
    } else {
        (void)memcpy(msg->seg0, payload.view.data, payload.view.size);
        msg->seg0_len = payload.view.size;
    }
    pending->lane           = make_lane(source_node_id, priority);
    pending->subject_id     = reader->base.subject_id;
    pending->has_subject_id = true;
    pending->message        = (cy_message_ts_t){ .timestamp = timestamp, .content = &msg->base };
}

/// 13-bit subscription callback. Must prepend a precomputed phony Cy session header.
static void v_on_msg_13b(canard_subscription_t* const self,
                         const canard_us_t            timestamp,
                         const canard_prio_t          priority,
                         const uint_least8_t          source_node_id,
                         const uint_least8_t          transfer_id,
                         const canard_payload_t       payload)
{
    (void)transfer_id;
    subject_reader_t* const reader = (subject_reader_t*)self->user_context;
    CY_ASSERT(reader != NULL);
    cy_can_t* const owner = reader->owner;
    CY_ASSERT(owner != NULL);
    pending_v1_t* const            pending = owner->pending_v1;
    subject_reader_pinned_t* const pinned  = as_pinned(reader);
    CY_ASSERT((pinned != NULL) && (pending != NULL) && (pending->message.content == NULL));
    const bool multiframe = (payload.origin.data != NULL);

    const size_t         inline_size = HEADER_BYTES + (multiframe ? 0 : payload.view.size);
    can_message_t* const msg         = make_message(owner, inline_size);
    if (msg == NULL) {
        if (multiframe) {
            owner->vtable->realloc(owner->user, payload.origin.data, 0);
        }
        owner->oom_count++;
        CY_TRACE(owner->base.cy,
                 "RX OOM S%08jx size=%zu multiframe=%d",
                 (uintmax_t)reader->base.subject_id,
                 payload.view.size,
                 (int)multiframe);
        return;
    }
    // Stamp precomputed phony header with incrementing tag. The counter is shared by all remotes.
    const uint64_t seqno = pinned->phony_seqno++;
    (void)memcpy(msg->seg0, pinned->phony_header, HEADER_BYTES);
    msg->seg0[1] = log2_floor(seqno + 1U); // log_seqno
    le_serialize_u64(msg->seg0 + 16, pinned->phony_tag_baseline + seqno);
    msg->seg0_len = HEADER_BYTES;

    if (multiframe) {
        msg->seg1     = payload.view.data;
        msg->seg1_len = payload.view.size;
        msg->origin   = payload.origin.data;
    } else {
        if (payload.view.size > 0) {
            (void)memcpy(msg->seg0 + HEADER_BYTES, payload.view.data, payload.view.size);
        }
        msg->seg0_len += payload.view.size;
    }
    pending->lane = make_lane(source_node_id, priority);
    pending->lane.id += REMOTE_ID_HEADERLESS;
    pending->subject_id     = reader->base.subject_id;
    pending->has_subject_id = true;
    pending->message        = (cy_message_ts_t){ .timestamp = timestamp, .content = &msg->base };
}

/// Service-ID 511 subscription callback for unicast transfers.
static void v_on_msg_unicast(canard_subscription_t* const self,
                             const canard_us_t            timestamp,
                             const canard_prio_t          priority,
                             const uint_least8_t          source_node_id,
                             const uint_least8_t          transfer_id,
                             const canard_payload_t       payload)
{
    (void)transfer_id;
    cy_can_t* const owner = (cy_can_t*)self->user_context;
    CY_ASSERT(owner != NULL);
    pending_v1_t* const pending = owner->pending_v1;
    CY_ASSERT((pending != NULL) && (pending->message.content == NULL));
    const bool multiframe = (payload.origin.data != NULL);

    can_message_t* const msg = make_message(owner, multiframe ? 0 : payload.view.size);
    if (msg == NULL) {
        if (multiframe) {
            owner->vtable->realloc(owner->user, payload.origin.data, 0);
        }
        owner->oom_count++;
        CY_TRACE(owner->base.cy,
                 "RX OOM N%016jx size=%zu multiframe=%d",
                 (uintmax_t)source_node_id,
                 payload.view.size,
                 (int)multiframe);
        return;
    }
    if (multiframe) {
        msg->seg1     = payload.view.data;
        msg->seg1_len = payload.view.size;
        msg->origin   = payload.origin.data;
    } else {
        (void)memcpy(msg->seg0, payload.view.data, payload.view.size);
        msg->seg0_len = payload.view.size;
    }
    pending->lane           = make_lane(source_node_id, priority);
    pending->has_subject_id = false;
    pending->message        = (cy_message_ts_t){ .timestamp = timestamp, .content = &msg->base };
}

static const canard_subscription_vtable_t sub_vtable_16b     = { .on_message = v_on_msg_16b };
static const canard_subscription_vtable_t sub_vtable_13b     = { .on_message = v_on_msg_13b };
static const canard_subscription_vtable_t sub_vtable_unicast = { .on_message = v_on_msg_unicast };

// =====================================================================================================================
// SUBJECT WRITER

static cy_subject_writer_t* v_subject_writer_new(cy_platform_t* const base, const uint32_t subject_id)
{
    cy_can_t* const         owner = (cy_can_t*)base;
    subject_writer_t* const self  = (subject_writer_t*)owner->vtable->realloc(owner->user, NULL, sizeof(*self));
    if (self != NULL) {
        (void)memset(self, 0, sizeof(*self));
        self->base.subject_id = subject_id;
    }
    CY_TRACE(owner->base.cy, "CAN writer S%08jx ptr=%p", (uintmax_t)subject_id, (void*)self);
    return (cy_subject_writer_t*)self;
}

static void v_subject_writer_destroy(cy_platform_t* const platform, cy_subject_writer_t* const base)
{
    cy_can_t* const         owner = (cy_can_t*)platform;
    subject_writer_t* const self  = (subject_writer_t*)base;
    if (owner->base.cy != NULL) {
        CY_TRACE(owner->base.cy, "S%08jx ptr=%p", (uintmax_t)self->base.subject_id, (void*)self);
    }
    owner->vtable->realloc(owner->user, self, 0);
}

/// True iff the outgoing message's topic hash is the compat hash for its subject-ID -- the N#N idiom.
static bool topic_is_compat_named(const uint32_t sid, const void* const header)
{
    uint_least8_t want[8];
    le_serialize_u64(want, compat_topic_hash(sid));
    return memcmp((const uint_least8_t*)header + 8U, want, sizeof(want)) == 0;
}

static cy_err_t v_subject_writer_send(cy_platform_t* const       platform,
                                      cy_subject_writer_t* const base,
                                      const cy_us_t              deadline,
                                      const cy_prio_t            priority,
                                      const cy_bytes_t           message)
{
    cy_can_t* const         owner = (cy_can_t*)platform;
    subject_writer_t* const self  = (subject_writer_t*)base;
    const uint32_t          sid   = base->subject_id;
    const uint_least8_t     ibm   = (uint_least8_t)((1U << owner->iface_count) - 1U);

    CY_ASSERT((message.data != NULL) && (message.size >= HEADER_BYTES));
    const bool     pinned      = (sid <= CY_SUBJECT_ID_PINNED_MAX);
    const bool     best_effort = (((const uint_least8_t*)message.data)[0] == 0); // header_msg_be
    const bool     use_13b     = pinned && best_effort && topic_is_compat_named(sid, message.data);
    const uint64_t e_oom       = owner->canard.err.oom;
    const uint64_t e_cap       = owner->canard.err.tx_capacity;

    bool ok = false;
    if (use_13b) { // V1.0 PATH: 13-bit subject-ID, strip the 24-byte Cy header.
        cy_bytes_t stripped = message;
        stripped.data       = (const char*)stripped.data + HEADER_BYTES;
        stripped.size -= HEADER_BYTES;
        if ((stripped.size == 0) && (stripped.next != NULL)) {
            stripped = *stripped.next;
        }
        ok = canard_publish_13b(&owner->canard,
                                deadline,
                                ibm,
                                (canard_prio_t)priority,
                                (uint16_t)sid,
                                self->next_tid_13b++,
                                cy_bytes_to_canard(stripped),
                                NULL);
    } else { // V1.1 PATH: 16-bit subject-ID, full message including Cy header.
        ok = canard_publish_16b(&owner->canard,
                                deadline,
                                ibm,
                                (canard_prio_t)priority,
                                (uint16_t)sid,
                                self->next_tid_16b++,
                                cy_bytes_to_canard(message),
                                NULL);
    }
    if (ok) {
        return CY_OK;
    }
    cy_err_t err = CY_ERR_ARGUMENT;
    if (owner->canard.err.oom > e_oom) {
        err = CY_ERR_MEMORY;
    } else if (owner->canard.err.tx_capacity > e_cap) {
        err = CY_ERR_CAPACITY;
    }
    CY_TRACE(owner->base.cy, "S%08jx path=%s err=%jd", (uintmax_t)sid, use_13b ? "13b" : "16b", (intmax_t)err);
    return err;
}

// =====================================================================================================================
// SUBJECT READER

static uint64_t v_random(cy_platform_t* const base);

static void build_phony_header(subject_reader_pinned_t* const self, const uint32_t subject_id)
{
    (void)memset(self->phony_header, 0, HEADER_BYTES);
    self->phony_header[3] = 0xFFU; // lage = -1 (int8_t)
    // log_timeout and log_backlog are zero: the tags are assigned upon arrival, so no older messages can follow.
    le_serialize_u32(&self->phony_header[4], (uint32_t)(UINT32_MAX - subject_id));
    le_serialize_u64(&self->phony_header[8], compat_topic_hash(subject_id));
}

static void reader_set_extent(subject_reader_t* const self, const size_t extent)
{
    self->base.extent                     = extent;
    self->sub_16b.extent                  = extent;
    subject_reader_pinned_t* const pinned = as_pinned(self);
    if (pinned != NULL) {
        pinned->sub_13b.extent = (extent > HEADER_BYTES) ? (extent - HEADER_BYTES) : 0;
    }
}

static void tombstone_remove(cy_can_t* const owner, subject_reader_t* const self)
{
    CY_ASSERT((owner != NULL) && (self != NULL));
    if (self->prev_tombstone != NULL) {
        self->prev_tombstone->next_tombstone = self->next_tombstone;
    } else {
        owner->tombstone_head = self->next_tombstone;
    }
    if (self->next_tombstone != NULL) {
        self->next_tombstone->prev_tombstone = self->prev_tombstone;
    } else {
        owner->tombstone_tail = self->prev_tombstone;
    }
    self->prev_tombstone = NULL;
    self->next_tombstone = NULL;
}

static void tombstone_enqueue(cy_can_t* const owner, subject_reader_t* const self)
{
    CY_ASSERT((owner != NULL) && (self != NULL));
    self->prev_tombstone = owner->tombstone_tail;
    self->next_tombstone = NULL;
    if (owner->tombstone_tail != NULL) {
        owner->tombstone_tail->next_tombstone = self;
    } else {
        owner->tombstone_head = self;
    }
    owner->tombstone_tail = self;
}

static subject_reader_t* tombstone_pop(cy_can_t* const owner)
{
    subject_reader_t* const out = owner->tombstone_head;
    if (out != NULL) {
        tombstone_remove(owner, out);
    }
    return out;
}

static subject_reader_t* reader_try_revive(cy_can_t* const owner, const uint32_t subject_id, const size_t extent)
{
    canard_subscription_t* const incumbent =
      canard_find_subscription(&owner->canard, canard_kind_message_16b, (uint16_t)subject_id);
    if (incumbent == NULL) {
        return NULL;
    }
    subject_reader_t* const self = (subject_reader_t*)incumbent->user_context;
    CY_ASSERT((self != NULL) && (self->owner == owner) && (self->base.subject_id == subject_id));
    if (as_pinned(self) != NULL) {
        canard_subscription_t* const incumbent_13b =
          canard_find_subscription(&owner->canard, canard_kind_message_13b, (uint16_t)subject_id);
        CY_ASSERT((incumbent_13b != NULL) && (((subject_reader_t*)incumbent_13b->user_context) == self));
        if ((incumbent_13b == NULL) || (((subject_reader_t*)incumbent_13b->user_context) != self)) {
            return NULL;
        }
    }
    tombstone_remove(owner, self);
    if (extent > self->base.extent) {
        reader_set_extent(self, extent);
    }
    return self;
}

/// Finalize a reader: unsubscribe from canard and free memory. Does NOT unlink from any list.
static void reader_finalize(cy_can_t* const owner, subject_reader_t* const self)
{
    CY_ASSERT((owner != NULL) && (self != NULL));
    if (owner->base.cy != NULL) {
        CY_TRACE(owner->base.cy, "S%08jx ptr=%p", (uintmax_t)self->base.subject_id, (void*)self);
    }
    canard_unsubscribe(&owner->canard, &self->sub_16b);
    subject_reader_pinned_t* const pinned = as_pinned(self);
    if (pinned != NULL) {
        canard_unsubscribe(&owner->canard, &pinned->sub_13b);
    }
    owner->vtable->realloc(owner->user, self, 0);
}

static cy_subject_reader_t* v_subject_reader_new(cy_platform_t* const base,
                                                 const uint32_t       subject_id,
                                                 const size_t         extent)
{
    cy_can_t* const         owner   = (cy_can_t*)base;
    const bool              pinned  = (subject_id <= CY_SUBJECT_ID_PINNED_MAX);
    const size_t            sz      = pinned ? sizeof(subject_reader_pinned_t) : sizeof(subject_reader_t);
    subject_reader_t* const revived = reader_try_revive(owner, subject_id, extent);
    if (revived != NULL) {
        CY_TRACE(owner->base.cy, "CAN revive S%08jx extent=%zu", (uintmax_t)subject_id, revived->base.extent);
        return (cy_subject_reader_t*)revived;
    }

    subject_reader_t* const self = (subject_reader_t*)owner->vtable->realloc(owner->user, NULL, sz);
    if (self == NULL) {
        return NULL;
    }
    (void)memset(self, 0, sz);
    self->base.subject_id = subject_id;
    self->base.extent     = extent;
    self->owner           = owner;

    // The extent from Cy already includes the header overhead.
    canard_subscription_t* const sub_16b = canard_subscribe_16b(&owner->canard,
                                                                &self->sub_16b,
                                                                (uint16_t)subject_id,
                                                                extent,
                                                                CANARD_DEFAULT_TRANSFER_ID_TIMEOUT_us,
                                                                &sub_vtable_16b);
    CY_ASSERT(sub_16b == &self->sub_16b);
    if (sub_16b != &self->sub_16b) {
        owner->vtable->realloc(owner->user, self, 0);
        return NULL;
    }
    self->sub_16b.user_context = self;

    if (pinned) {
        subject_reader_pinned_t* const p = (subject_reader_pinned_t*)self;
        // 13-bit payload does not include the Cy header; we prepend it ourselves.
        const size_t extent_13b = (extent > HEADER_BYTES) ? (extent - HEADER_BYTES) : 0;
        CY_ASSERT(canard_find_subscription(&owner->canard, canard_kind_message_13b, (uint16_t)subject_id) == NULL);
        canard_subscription_t* const sub_13b = canard_subscribe_13b(&owner->canard,
                                                                    &p->sub_13b,
                                                                    (uint16_t)subject_id,
                                                                    extent_13b,
                                                                    CANARD_DEFAULT_TRANSFER_ID_TIMEOUT_us,
                                                                    &sub_vtable_13b);
        CY_ASSERT(sub_13b == &p->sub_13b);
        if (sub_13b != &p->sub_13b) {
            canard_unsubscribe(&owner->canard, &self->sub_16b);
            owner->vtable->realloc(owner->user, self, 0);
            return NULL;
        }
        p->sub_13b.user_context = self;
        p->phony_tag_baseline   = v_random(base);
        build_phony_header(p, subject_id);
    }

    CY_TRACE(owner->base.cy, "CAN reader S%08jx extent=%zu pinned=%d", (uintmax_t)subject_id, extent, (int)pinned);
    return (cy_subject_reader_t*)self;
}

/// Tombstone a reader: unlink from main list, add to tombstone list for deferred finalization.
static void v_subject_reader_destroy(cy_platform_t* const platform, cy_subject_reader_t* const base)
{
    cy_can_t* const         owner = (cy_can_t*)platform;
    subject_reader_t* const self  = (subject_reader_t*)base;
    if (owner->base.cy != NULL) {
        CY_TRACE(owner->base.cy, "tombstone S%08jx ptr=%p", (uintmax_t)self->base.subject_id, (void*)self);
    }
    tombstone_enqueue(owner, self);
}

static void v_subject_reader_extent_set(cy_platform_t* const       base,
                                        cy_subject_reader_t* const reader_base,
                                        const size_t               extent)
{
    (void)base;
    subject_reader_t* const self = (subject_reader_t*)reader_base;
    if (extent > self->base.extent) {
        CY_TRACE(self->owner->base.cy, "S%08jx %zu->%zu", (uintmax_t)self->base.subject_id, self->base.extent, extent);
    }
    reader_set_extent(self, extent);
}

// =====================================================================================================================
// UNICAST

static cy_err_t v_unicast_send(cy_platform_t* const   base,
                               const cy_lane_t* const lane,
                               const cy_us_t          deadline,
                               const cy_bytes_t       message)
{
    cy_can_t* const     owner  = (cy_can_t*)base;
    const uint_least8_t remote = lane->ctx.state[0];
    if ((remote > CANARD_NODE_ID_MAX) || (lane->id != remote)) {
        return CY_ERR_ARGUMENT;
    }
    const uint64_t      e_oom  = owner->canard.err.oom;
    const uint64_t      e_cap  = owner->canard.err.tx_capacity;
    const uint_least8_t tid    = owner->unicast_tid[remote];
    owner->unicast_tid[remote] = (uint_least8_t)((tid + 1U) % CANARD_TRANSFER_ID_MODULO);
    const bool ok              = canard_request(&owner->canard,
                                   deadline,
                                   (canard_prio_t)lane->prio,
                                   UNICAST_SERVICE_ID,
                                   remote,
                                   tid,
                                   cy_bytes_to_canard(message),
                                   NULL);
    if (ok) {
        CY_TRACE(owner->base.cy, "N%016jx OK", (uintmax_t)lane->id);
        return CY_OK;
    }
    cy_err_t err = CY_ERR_ARGUMENT;
    if (owner->canard.err.oom > e_oom) {
        err = CY_ERR_MEMORY;
    } else if (owner->canard.err.tx_capacity > e_cap) {
        err = CY_ERR_CAPACITY;
    }
    CY_TRACE(owner->base.cy, "N%016jx FAILURE err=%jd", (uintmax_t)lane->id, (intmax_t)err);
    return err;
}

static void v_unicast_extent_set(cy_platform_t* const base, const size_t extent)
{
    cy_can_t* const owner = (cy_can_t*)base;
    if (extent > owner->unicast_sub.extent) {
        CY_TRACE(owner->base.cy, "%zu->%zu", owner->unicast_sub.extent, extent);
        owner->unicast_sub.extent = extent;
    }
}

// =====================================================================================================================
// EVENT LOOP

static void deliver_pending_v1(cy_can_t* owner, pending_v1_t* pending);
static void deliver_pending_v0(cy_can_t* owner, pending_v0_t* pending);

static void ingest_frame(cy_can_t* const owner, const cy_can_rx_t* const frame)
{
    const canard_bytes_t can_data   = { .size = frame->len, .data = frame->data };
    pending_v1_t         pending_v1 = { 0 };
    pending_v0_t         pending_v0 = { 0 };
    CY_ASSERT((owner->pending_v1 == NULL) && (owner->pending_v0 == NULL));
    owner->pending_v1 = &pending_v1;
    owner->pending_v0 = &pending_v0;
    (void)canard_ingest_frame(&owner->canard, frame->timestamp, frame->iface_index, frame->can_id, can_data);
    owner->pending_v1 = NULL;
    owner->pending_v0 = NULL;
    deliver_pending_v0(owner, &pending_v0);
    deliver_pending_v1(owner, &pending_v1);
}

static void poll(cy_can_t* const owner, const uint_least8_t iface_bitmap)
{
    canard_poll(&owner->canard, iface_bitmap);
    subject_reader_t* const rd = tombstone_pop(owner);
    if (rd != NULL) {
        reader_finalize(owner, rd);
    }
}

static void spin_blocking(cy_can_t* const owner, const uint_least8_t iface_bitmap, const cy_us_t deadline)
{
    while (true) {
        poll(owner, iface_bitmap);
        const uint_least8_t tx_pending = canard_pending_ifaces(&owner->canard);
        cy_can_rx_t         frame      = { 0 };
        if (owner->vtable->rx(owner->user, &frame, deadline, tx_pending)) {
            ingest_frame(owner, &frame);
            if (frame.timestamp > deadline) {
                break;
            }
        } else {
            if (owner->vtable->now(owner->user) > deadline) {
                break;
            }
        }
    }
}

// Do not stop at the frames that are newer than the call: the driver may timestamp them when they are read.
static void spin_nonblocking(cy_can_t* const owner, const uint_least8_t iface_bitmap, const cy_us_t now)
{
    for (size_t i = 0; i < CY_CAN_NONBLOCKING_SPIN_LIMIT; i++) {
        poll(owner, iface_bitmap);
        const uint_least8_t tx_pending = canard_pending_ifaces(&owner->canard);
        cy_can_rx_t         frame      = { 0 };
        if (!owner->vtable->rx(owner->user, &frame, now, tx_pending)) {
            return;
        }
        ingest_frame(owner, &frame);
    }
}

static cy_err_t v_spin(cy_platform_t* const base, const cy_us_t deadline)
{
    cy_can_t* const     owner        = (cy_can_t*)base;
    const uint_least8_t iface_bitmap = (uint_least8_t)((1U << owner->iface_count) - 1U);
    const cy_us_t       now          = owner->vtable->now(owner->user);
    if (deadline > now) {
        spin_blocking(owner, iface_bitmap, deadline);
    } else {
        spin_nonblocking(owner, iface_bitmap, now);
    }
    canard_poll(&owner->canard, iface_bitmap);
    return CY_OK;
}

// =====================================================================================================================
// MISC

static cy_us_t v_now(cy_platform_t* const base)
{
    const cy_can_t* const owner = (const cy_can_t*)base;
    return owner->vtable->now(owner->user);
}

static void* v_realloc(cy_platform_t* const base, void* const ptr, const size_t new_size)
{
    const cy_can_t* const owner = (const cy_can_t*)base;
    return owner->vtable->realloc(owner->user, ptr, new_size);
}

static uint64_t v_random(cy_platform_t* const base)
{
    cy_can_t* const owner = (cy_can_t*)base;
    owner->prng_state += 0xA0761D6478BD642FULL;
    return rapidhash_withSeed(&owner->prng_state, sizeof(uint64_t), (uintptr_t)owner);
}

static const cy_platform_vtable_t platform_vtable = { .subject_writer_new        = v_subject_writer_new,
                                                      .subject_writer_destroy    = v_subject_writer_destroy,
                                                      .subject_writer_send       = v_subject_writer_send,
                                                      .subject_reader_new        = v_subject_reader_new,
                                                      .subject_reader_destroy    = v_subject_reader_destroy,
                                                      .subject_reader_extent_set = v_subject_reader_extent_set,
                                                      .unicast                   = v_unicast_send,
                                                      .unicast_extent_set        = v_unicast_extent_set,
                                                      .spin                      = v_spin,
                                                      .now                       = v_now,
                                                      .realloc                   = v_realloc,
                                                      .random                    = v_random };

// =====================================================================================================================
// PUBLIC API

static cy_can_t* as_cy_can(cy_platform_t* const base)
{
    return ((base != NULL) && (base->vtable == &platform_vtable)) ? (cy_can_t*)base : NULL;
}

static const cy_can_t* as_cy_can_const(const cy_platform_t* const base)
{
    return ((base != NULL) && (base->vtable == &platform_vtable)) ? (const cy_can_t*)base : NULL;
}

cy_platform_t* cy_can_new(const uint_least8_t          iface_count,
                          const size_t                 tx_queue_capacity,
                          const size_t                 filter_count,
                          const uint64_t               prng_seed,
                          const cy_can_vtable_t* const vtable,
                          void* const                  user)
{
    if ((vtable == NULL) || (vtable->tx_classic == NULL) || (vtable->rx == NULL) || (vtable->now == NULL) ||
        (vtable->realloc == NULL) || (iface_count == 0) || (iface_count > CANARD_IFACE_COUNT)) {
        return NULL;
    }
    cy_can_t* const self = (cy_can_t*)vtable->realloc(user, NULL, sizeof(cy_can_t));
    if (self == NULL) {
        return NULL;
    }
    (void)memset(self, 0, sizeof(*self));
    self->prng_state  = prng_seed ^ (uintptr_t)self;
    self->vtable      = vtable;
    self->user        = user;
    self->iface_count = iface_count;

    self->base.subject_id_modulus = CY_SUBJECT_ID_MODULUS_16bit;
    self->base.vtable             = &platform_vtable;

    const bool                   filtering_enabled = (filter_count > 0U) && (vtable->filter != NULL);
    const canard_vtable_t* const canard_vtable     = filtering_enabled ? &canard_vtbl_filter : &canard_vtbl_no_filter;
    const uint_least8_t          iface_bitmap      = (uint_least8_t)((1U << iface_count) - 1U);
    const bool                   ok                = canard_new(&self->canard,
                               canard_vtable,
                               make_mem_set(self),
                               iface_bitmap,
                               tx_queue_capacity,
                               v_random(&self->base),
                               filtering_enabled ? filter_count : 0U);
    if (!ok) {
        vtable->realloc(user, self, 0);
        return NULL;
    }
    self->canard.tx.fd        = (vtable->tx_fd != NULL);
    self->canard.user_context = self;

    canard_subscription_t* const sub_uni = canard_subscribe_request(&self->canard,
                                                                    &self->unicast_sub,
                                                                    UNICAST_SERVICE_ID,
                                                                    UNICAST_EXTENT_INITIAL,
                                                                    CANARD_DEFAULT_TRANSFER_ID_TIMEOUT_us,
                                                                    &sub_vtable_unicast);
    if (sub_uni != &self->unicast_sub) {
        canard_destroy(&self->canard);
        vtable->realloc(user, self, 0);
        return NULL;
    }
    self->unicast_sub.user_context = self;
    return &self->base;
}

void* cy_can_user(const cy_platform_t* const base)
{
    const cy_can_t* const owner = as_cy_can_const(base);
    return (owner != NULL) ? owner->user : NULL;
}

canard_t* cy_can_canard(const cy_platform_t* const base)
{
    const cy_can_t* const owner = as_cy_can_const(base);
    return (owner != NULL) ? (canard_t*)&owner->canard : NULL;
}

void cy_can_destroy(cy_platform_t* const base)
{
    cy_can_t* const owner = as_cy_can(base);
    if (owner == NULL) {
        return;
    }
    CY_ASSERT((owner->pending_v1 == NULL) && (owner->pending_v0 == NULL));
    while (owner->tombstone_head != NULL) {
        subject_reader_t* const rd = tombstone_pop(owner);
        CY_ASSERT(rd != NULL);
        reader_finalize(owner, rd);
    }
    canard_unsubscribe(&owner->canard, &owner->unicast_sub);
    canard_destroy(&owner->canard);
    owner->vtable->realloc(owner->user, owner, 0);
}

// =====================================================================================================================
//                                      LEGACY UAVCAN V0 / DRONECAN WIRE COMPATIBILITY API
// =====================================================================================================================

struct cy_can_v0_subscription_t
{
    cy_can_t*               owner;
    canard_subscription_t   sub;
    cy_user_context_t       context;
    cy_can_v0_on_transfer_t callback;
};

static void v_on_msg_v0(canard_subscription_t* const self,
                        const canard_us_t            timestamp,
                        const canard_prio_t          priority,
                        const uint_least8_t          source_node_id,
                        const uint_least8_t          transfer_id,
                        const canard_payload_t       payload)
{
    cy_can_v0_subscription_t* const sub = (cy_can_v0_subscription_t*)self->user_context;
    CY_ASSERT((sub != NULL) && (sub->owner != NULL));
    cy_can_t* const     owner   = sub->owner;
    pending_v0_t* const pending = owner->pending_v0;
    CY_ASSERT((pending != NULL) && (pending->payload.view.data == NULL));
    pending->subscription   = sub;
    pending->timestamp      = timestamp;
    pending->priority       = priority;
    pending->source_node_id = source_node_id;
    pending->transfer_id    = transfer_id;
    pending->payload        = payload;
    if (payload.origin.data == NULL) {
        CY_ASSERT(payload.view.size <= sizeof(pending->single_frame_data));
        (void)memcpy(pending->single_frame_data, payload.view.data, payload.view.size);
        pending->payload.view.data = pending->single_frame_data;
    }
}

static const canard_subscription_vtable_t sub_vtable_v0 = { .on_message = v_on_msg_v0 };

static void deliver_pending_v1(cy_can_t* const owner, pending_v1_t* const pending)
{
    if (pending->message.content != NULL) {
        const cy_lane_t       lane           = pending->lane;
        const uint32_t        subject_id     = pending->subject_id;
        const bool            has_subject_id = pending->has_subject_id;
        const cy_message_ts_t message        = pending->message;
        pending->message.content             = NULL;
        cy_on_message(&owner->base, lane, has_subject_id ? &subject_id : NULL, message);
    }
}

static void deliver_pending_v0(cy_can_t* const owner, pending_v0_t* const pending)
{
    if (pending->payload.view.data != NULL) {
        const cy_can_v0_subscription_t* const sub            = pending->subscription;
        const canard_us_t                     timestamp      = pending->timestamp;
        const canard_prio_t                   priority       = pending->priority;
        const uint_least8_t                   source_node_id = pending->source_node_id;
        const uint_least8_t                   transfer_id    = pending->transfer_id;
        const canard_payload_t                payload        = pending->payload;
        const cy_can_v0_on_transfer_t         cb             = sub->callback;
        pending->payload.view.data                           = NULL;
        if (cb != NULL) {
            cb((cy_can_v0_subscription_t*)sub,
               timestamp,
               (cy_prio_t)priority,
               source_node_id,
               transfer_id,
               (cy_bytes_t){ .size = payload.view.size, .data = payload.view.data, .next = NULL });
        }
        if (payload.origin.data != NULL) {
            owner->vtable->realloc(owner->user, payload.origin.data, 0);
        }
    }
}

cy_can_v0_subscription_t* cy_can_v0_subscribe(cy_platform_t* const base,
                                              const uint16_t       data_type_id,
                                              const uint16_t       crc_seed,
                                              const size_t         extent,
                                              const cy_us_t        transfer_id_timeout)
{
    cy_can_t* const owner = as_cy_can(base);
    if (owner == NULL) {
        return NULL;
    }
    if (canard_find_subscription(&owner->canard, canard_kind_v0_message, data_type_id) != NULL) {
        return NULL;
    }
    cy_can_v0_subscription_t* const self =
      (cy_can_v0_subscription_t*)owner->vtable->realloc(owner->user, NULL, sizeof(*self));
    if (self == NULL) {
        return NULL;
    }
    (void)memset(self, 0, sizeof(*self));
    self->owner = owner;
    const canard_us_t tid_timeout =
      (transfer_id_timeout < 0) ? (canard_us_t)CANARD_DEFAULT_TRANSFER_ID_TIMEOUT_us : transfer_id_timeout;
    canard_subscription_t* const sub =
      canard_v0_subscribe(&owner->canard, &self->sub, data_type_id, crc_seed, extent, tid_timeout, &sub_vtable_v0);
    if (sub != &self->sub) {
        owner->vtable->realloc(owner->user, self, 0);
        return NULL;
    }
    self->sub.user_context = self;
    CY_TRACE(owner->base.cy, "DTID=%ju extent=%zu ptr=%p", (uintmax_t)data_type_id, extent, (void*)self);
    return self;
}

cy_user_context_t cy_can_v0_subscription_context(const cy_can_v0_subscription_t* const subscription)
{
    return (subscription != NULL) ? subscription->context : CY_USER_CONTEXT_EMPTY;
}

void cy_can_v0_subscription_context_set(cy_can_v0_subscription_t* const subscription, const cy_user_context_t context)
{
    if (subscription != NULL) {
        subscription->context = context;
    }
}

cy_can_v0_on_transfer_t cy_can_v0_subscription_callback(const cy_can_v0_subscription_t* const subscription)
{
    return (subscription != NULL) ? subscription->callback : NULL;
}

void cy_can_v0_subscription_callback_set(cy_can_v0_subscription_t* const subscription,
                                         const cy_can_v0_on_transfer_t   callback)
{
    if (subscription != NULL) {
        subscription->callback = callback;
    }
}

void cy_can_v0_unsubscribe(cy_can_v0_subscription_t* const self)
{
    if (self != NULL) {
        cy_can_t* const owner = self->owner;
        if (owner == NULL) {
            return;
        }
        CY_TRACE(owner->base.cy, "DTID=%ju ptr=%p", (uintmax_t)self->sub.port_id, (void*)self);
        canard_unsubscribe(&owner->canard, &self->sub);
        owner->vtable->realloc(owner->user, self, 0);
    }
}

cy_err_t cy_can_v0_publish(cy_platform_t* const base,
                           const cy_us_t        deadline,
                           const cy_prio_t      priority,
                           const uint16_t       data_type_id,
                           const uint16_t       crc_seed,
                           const uint_least8_t  transfer_id,
                           const cy_bytes_t     payload)
{
    cy_can_t* const owner = as_cy_can(base);
    if ((owner == NULL) || (deadline < 0) || ((payload.data == NULL) && (payload.size > 0))) {
        return CY_ERR_ARGUMENT;
    }
    const uint_least8_t ibm   = (uint_least8_t)((1U << owner->iface_count) - 1U);
    const uint64_t      e_oom = owner->canard.err.oom;
    const uint64_t      e_cap = owner->canard.err.tx_capacity;
    const bool          ok    = canard_v0_publish(&owner->canard,
                                      deadline,
                                      ibm,
                                      (canard_prio_t)priority,
                                      data_type_id,
                                      crc_seed,
                                      transfer_id,
                                      cy_bytes_to_canard(payload),
                                      NULL);
    if (ok) {
        return CY_OK;
    }
    cy_err_t err = CY_ERR_ARGUMENT;
    if (owner->canard.err.oom > e_oom) {
        err = CY_ERR_MEMORY;
    } else if (owner->canard.err.tx_capacity > e_cap) {
        err = CY_ERR_CAPACITY;
    }
    CY_TRACE(owner->base.cy, "DTID=%ju err=%jd", (uintmax_t)data_type_id, (intmax_t)err);
    return err;
}
