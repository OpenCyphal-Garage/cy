//                            ____                   ______            __          __
//                           / __ `____  ___  ____  / ____/_  ______  / /_  ____  / /
//                          / / / / __ `/ _ `/ __ `/ /   / / / / __ `/ __ `/ __ `/ /
//                         / /_/ / /_/ /  __/ / / / /___/ /_/ / /_/ / / / / /_/ / /
//                         `____/ .___/`___/_/ /_/`____/`__, / .___/_/ /_/`__,_/_/
//                             /_/                     /____/_/
//
// The API documentation is provided in cy.h. Platform abstraction API is in cy_platform.h.
// This file is not intended to be read by library users.
//
// Copyright (c) Pavel Kirienko <pavel@opencyphal.org>

// ReSharper disable CppDFATimeOver
// ReSharper disable CppDFAConstantParameter
// ReSharper disable CppDFANullDereference

#include "cy.h"
#include "cy_platform.h"
#include <stdint.h>

// Configure cavl2.h. Key definitions must be provided before including the header.
#define CAVL2_RELATION int32_t
#define CAVL2_T        cy_tree_t
#ifndef CAVL2_ASSERT
#define CAVL2_ASSERT(x) CY_ASSERT(x)
#endif
typedef struct cy_tree_t cy_tree_t;
struct cy_tree_t
{
    cy_tree_t*  up;
    cy_tree_t*  lr[2];
    int_fast8_t bf;
};
#include <cavl2.h>

// The scheduler makes use of the configured cavl2.h, so it comes after.
#include <olga_scheduler.h>

// Configure rapidhash.
#define RAPIDHASH_COMPACT
#include <rapidhash.h>

// Standard library includes come last.
#include <string.h>
#if CY_CONFIG_TRACE
#include <stdio.h>
#endif

#if __STDC_VERSION__ < 201112L
#define static_assert(x, ...)        typedef char _static_assert_gl(_static_assertion_, __LINE__)[(x) ? 1 : -1]
#define _static_assert_gl(a, b)      _static_assert_gl_impl(a, b)
#define _static_assert_gl_impl(a, b) a##b
#endif

#define KILO 1000LL
#define MEGA 1000000LL

#define BIG_BANG INT64_MIN

// The log-age of a newly created topic.
#define LAGE_MIN (-1)

// Log-age is the log2 of seconds; this ensures sane limits and avoids signed overflow in microsecond reconstruction.
// For reference, 2**35 seconds is a little over one millennium.
#define LAGE_MAX 35

// Eviction counter threshold for pinned topics. A topic is pinned when evictions >= EVICTIONS_PINNED_MIN.
// The pinned subject-ID is (UINT32_MAX-evictions), in [0, CY_SUBJECT_ID_PINNED_MAX].
// Normal eviction counters never approach this range in practice (would take ~136 years of continuous churn at 1 Hz).
// If they ever did, the topic would auto-pin to subject 8191, preventing the deadly eviction counter wraparound.
#define EVICTIONS_PINNED_MIN (UINT32_MAX - CY_SUBJECT_ID_PINNED_MAX) // 0xFFFFE000

#define GOSSIP_PERIOD_DITHER_RATIO 8

// What we remember about past messages, and about the topics that are not used locally, is discarded after this time.
//
// - The logs of the messages and responses received from a remote are needed to recognize duplicates.
//   If the connectivity is lost for longer than this, a message received shortly before that may be delivered again.
//   Larger values mean that the logs of the remotes that are gone, and of the completed requests, are kept for longer.
//   The same applies to the states of the ordered subscribers, so this also limits the reordering window.
//
// - A topic will be deleted after it's been idle for this long. Here, "idle" means no local publishers or verbatim
//   subscribers, and, if there are pattern subscribers, also no messages received from this topic and no gossips seen
//   on the network. The logs belong to the topic, so they cannot outlive it.
#ifndef SESSION_LIFETIME_us
#define SESSION_LIFETIME_us (600 * MEGA)
#endif

// Used to derive the actual ack timeout; see the publisher. The user can change it at runtime.
#define ACK_BASELINE_DEFAULT_TIMEOUT_us (16 * KILO)

// The interval between retransmissions grows exponentially up to this limit; the user can change it at runtime.
// It must be much shorter than SESSION_LIFETIME_us such that the remote states survive the loss of several attempts.
// An attempt is aborted when the next one is due, so only the last one can take longer than this to transmit.
// Longer intervals delay the delivery after a loss of connectivity, or prevent it if the deadline is near.
// Shorter intervals cause more useless traffic while the remote is not reachable. For example, for 2400 messages sent
// at 1 Hz with the deadline of 15 minutes, of which 600 are sent while the remote is not reachable for 10 minutes:
//
//      Limit [s]   Transmissions   Messages lost   Mean delivery delay after the remote is reachable again [s]
//      none         8136           337             44
//      60           9779             0             28
//      30          12209             0             15
//      10          23270             0              5
#define ACK_TIMEOUT_MAX_DEFAULT_us (30 * MEGA)

// How long the log of the messages recently received from a remote is retained after its last reliable message.
//
// A log is kept per publishing remote and topic.
// Small values introduce the risk of delivering the same message twice after a loss of connectivity. Values that are
// not several times greater than the interval between the retransmissions introduce this risk even if only a few
// packets are lost.
#ifndef CY_CONFIG_DEDUP_RETENTION_us
#define CY_CONFIG_DEDUP_RETENTION_us SESSION_LIFETIME_us
#endif
// NOLINTNEXTLINE(*redundant*)
static_assert((CY_CONFIG_DEDUP_RETENTION_us) <= SESSION_LIFETIME_us, "state is destroyed along with its topic");

// How long completed reliable-request ACK state is retained to answer retransmits.
//
// Each completed request keeps a small record if it received a reliable response, plus a log per responding remote if
// there was more than one such response.
//
// Applications that are memory-constrained, request-intensive, and receive reliable responses may choose to downsize
// this to reduce the memory pressure from retained ACK markers in case an ACK transmission has failed.
// Small values introduce the risk of the server reading a NACK for a retried reliable response where the original
// response was an ACK; some applications, in particular those that don't use streaming, are tolerant to this which
// enables memory savings.
#ifndef CY_CONFIG_REQUEST_ACK_RETENTION_us
#define CY_CONFIG_REQUEST_ACK_RETENTION_us SESSION_LIFETIME_us
#endif
// NOLINTNEXTLINE(*redundant*)
static_assert((CY_CONFIG_REQUEST_ACK_RETENTION_us) <= SESSION_LIFETIME_us, "state is destroyed along with its topic");

// Largest backward monotonic-counter jump still treated as delayed traffic from the current session.
// Anything beyond that is considered a restart of the remote, which chooses a new random 64-bit starting point.
// If this is too large, a restarted remote may be ignored; the probability is negligible if this is far below 2**64.
// If this is too small, very late retransmissions are mistaken for a restart. Publishers give up well before that
// because newer messages may overtake a retransmission.
#define SESSION_COUNTER_MAX_BACKWARD_LAG 1000000ULL

#define TREE_NULL ((cy_tree_t){ NULL, { NULL, NULL }, 0 })

static const cy_str_t str_invalid = { .len = SIZE_MAX, .str = NULL };

// For printf-style formatting of cy_str_t.
#define STRFMT_ARG(s) ((int)(s).len), (s).str

typedef unsigned char byte_t;

typedef struct cy_list_member_t cy_list_member_t;
struct cy_list_member_t
{
    cy_list_member_t* next;
    cy_list_member_t* prev;
};
typedef struct cy_list_t
{
    cy_list_member_t* head; // NULL if list empty
    cy_list_member_t* tail; // NULL if list empty
} cy_list_t;

struct cy_t
{
    cy_platform_t* platform;

    olga_t olga;

    // Namespace is a prefix added to all topics created on this instance, unless the topic name starts with `/`.
    // Local node name is prefixed to the topic name if it starts with `~/`.
    // The final resolved topic name exchanged on the wire has the leading/trailing/duplicate separators removed.
    // Both strings are stored in the same heap block pointed to by `home`. Both are NUL-terminated.
    cy_str_t home;
    cy_str_t ns;

    // Name remapping configuration. Keys are normalized from-prefixes.
    // Values are heap-allocated NUL-terminated to-prefix strings owned by this cy_t.
    wkv_t remap;

    // Topics are indexed in multiple ways for various lookups.
    // Pinned topics are identified by evictions >= EVICTIONS_PINNED_MIN, not by their hash.
    wkv_t      topics_by_name;       // Contains ALL topics, may be empty.
    cy_tree_t* topics_by_hash;       // ditto
    cy_tree_t* topics_by_subject_id; // Non-pinned only. Pinned topics are excluded because
                                     // multiple topics may share a pinned subject-ID (non-unique mapping).

    cy_list_t list_implicit; // Most recently animated topic is at the head.

    // Every newly created topic name is routed against the patterns here, whether learned from a gossip or created
    // locally; on a match, a subscription is constructed automatically. If a new topic instance has to be created for
    // a gossip-learned match, such instance is called implicit; implicit instances are retired automatically when
    // there are no explicit counterparts left and there is no traffic on the topic for a while.
    // The values of these tree nodes point to instances of subscriber_root_t.
    wkv_t subscribers_by_name;    // Both explicit and patterns.
    wkv_t subscribers_by_pattern; // Only patterns; routed against every newly created topic.

    // Pending network state indexes. Removal is guided by remote nodes and by deadline (via olga).
    cy_tree_t* respond_futures_by_tag;

    size_t unicast_extent;

    cy_us_t ts_started;
    cy_us_t ack_baseline_timeout;
    cy_us_t ack_timeout_max;

    // Access to the broadcast subject.
    cy_subject_reader_t* broad_reader;
    cy_subject_writer_t* broad_writer;

    // Topic allocation CRDT gossip states.
    cy_us_t    gossip_period;
    cy_us_t    gossip_urgent_delay_max;
    byte_t     gossip_broadcast_ratio; // Nth gossip per topic is broadcast for observability.
    uint32_t   gossip_shard_count;
    cy_tree_t* writers; // writer_t AVL tree. Shared between topic subjects and gossip shards.
    cy_tree_t* readers; // reader_t AVL tree. Shared between topic subjects and gossip shards.

    // Slow topic iteration state. Updated every spin; when NULL, restart from scratch.
    cy_topic_t* topic_iter;

    cy_diag_t* diags;
};

#define ON_ASYNC_ERROR(cy, topic, error) diag_async_error((cy), (topic), (error), __LINE__)

// Side-effect-safe helper for ON_ASYNC_ERROR() that guarantees a single evaluation of the error expression.
#define ON_ASYNC_ERROR_IF(cy, topic, error)                \
    do {                                                   \
        const cy_err_t _error_result_ = (error);           \
        if (_error_result_ != CY_OK) {                     \
            ON_ASYNC_ERROR((cy), (topic), _error_result_); \
        }                                                  \
    } while (0)

// The header size is added to the user-supplied extent value.
// We use a fixed-size header to simplify parsing and also to provide enough space to ensure natural alignment.
#define HEADER_BYTES 24U

typedef enum
{
    header_msg_be   = 0,
    header_msg_rel  = 1,
    header_msg_ack  = 2,
    header_msg_nack = 3,
    header_rsp_be   = 4,
    header_rsp_rel  = 5,
    header_rsp_ack  = 6,
    header_rsp_nack = 7,
    header_gossip   = 8,
    header_scout    = 9,
} header_type_t;

#define SEQNO40_MASK ((1ULL << 40U) - 1ULL)

static uint32_t topic_subject_id(const cy_topic_t* const topic);
static bool     str_valid(const cy_str_t str);
static size_t   name_normalized_len(const cy_str_t name);
static cy_str_t name_normalize(const cy_str_t part, const size_t dest_size, char* const dest);
static cy_str_t name_consume_pin_suffix(const cy_str_t name, uint16_t* const out_pin);
static bool     name_is_verbatim(const cy_str_t name);

static void diag_async_error(cy_t* const cy, cy_topic_t* const topic, const cy_err_t error, const uint16_t line_number);
static void diag_topic_created(cy_topic_t* const topic);
static void diag_topic_destroyed(cy_topic_t* const topic);
static void diag_topic_reallocated(cy_topic_t* const topic);
static void diag_gossip_processed(cy_t* const cy, cy_topic_t* const topic, const cy_str_t name, const uint64_t hash);

static size_t  larger(const size_t a, const size_t b) { return (a > b) ? a : b; }
static size_t  smaller(const size_t a, const size_t b) { return (a < b) ? a : b; }
static int64_t max_i64(const int64_t a, const int64_t b) { return (a > b) ? a : b; }
static int64_t min_i64(const int64_t a, const int64_t b) { return (a < b) ? a : b; }
static cy_us_t later(const cy_us_t a, const cy_us_t b) { return max_i64(a, b); }
static cy_us_t sooner(const cy_us_t a, const cy_us_t b) { return min_i64(a, b); }

// Number of leading zeros in [0,64]. No special casing for zero argument -- returns 64.
static byte_t clz64(const uint64_t x)
{
#if defined(__GNUC__) || defined(__clang__) || defined(__CC_ARM)
    return (x > 0) ? (byte_t)__builtin_clzll(x) : 64;
#else
#error "No known intrinsics available; please provide fallback emulation"
#endif
}

// Returns -1 if the argument is zero to allow contiguous comparison.
static int_fast8_t log2_floor(const uint64_t x) { return (int_fast8_t)(63 - (int_fast8_t)clz64(x)); }

// Convert log2(seconds) into microseconds. Inputs are clamped to the valid wire/storage range [LAGE_MIN, LAGE_MAX].
// Negative values are treated as zero to allow contiguous comparison, mirroring log2_floor().
static cy_us_t lage_to_us(const int_fast8_t lage)
{
    if (lage < 0) {
        return 0;
    }
    const uint_fast8_t clamped = (uint_fast8_t)((lage > LAGE_MAX) ? LAGE_MAX : lage);
    return (INT64_C(1) << clamped) * MEGA; // NOLINT(*-signed-bitwise)
}

// The remaining time is rounded up to whole seconds, at least 1, so it is less than 2**(result+1) unless capped.
static byte_t us_to_log_timeout(const cy_us_t remaining)
{
    return (byte_t)min_i64(log2_floor((uint64_t)((later(remaining, 1) - 1) / MEGA) + 1U), 15);
}

// The range is [min, max). Returns min unless min < max.
static int64_t random_int(const cy_t* const cy, const int64_t min, const int64_t max)
{
    if (min < max) {
        return (int64_t)(cy->platform->vtable->random(cy->platform) % (uint64_t)(max - min)) + min;
    }
    return min;
}

static bool is_whitespace(const char c)
{
    return (c == ' ') || (c == '\t') || (c == '\n') || (c == '\r') || (c == '\x0b') || (c == '\x0c');
}

// ReSharper disable once CppParameterMayBeConstPtrOrRef
static void* wkv_realloc(wkv_t* const self, void* ptr, const size_t new_size)
{
    return ((cy_t*)self->context)->platform->vtable->realloc(((cy_t*)self->context)->platform, ptr, new_size);
}

static void* mem_alloc(const cy_t* const cy, const size_t size)
{
    CY_ASSERT(cy != NULL);
    return cy->platform->vtable->realloc(cy->platform, NULL, size);
}

static void* mem_alloc_zero(const cy_t* const cy, const size_t size)
{
    void* const out = mem_alloc(cy, size);
    if (out != NULL) {
        memset(out, 0, size);
    }
    return out;
}

static void mem_free(const cy_t* const cy, void* ptr)
{
    CY_ASSERT(cy != NULL);
    if (ptr != NULL) {
        cy->platform->vtable->realloc(cy->platform, ptr, 0); // NOLINT(*NullDereference)
    }
}

// The maximum chunk allocation is optimized to minimize heap fragmentation. See o1heap for theory.
// This is only used with reliable transmissions where the library needs to store the payload for possible retransmits.
#define BYTES_DUP_CHUNK (1024U - (sizeof(void*) * 2U))

// Used as a placeholder to represent empty bytes with bytes_dup()/undup() without special-casing empty messages.
static const cy_bytes_t bytes_empty_sentinel = { .size = 0, .data = "", .next = NULL };

// Frees all memory allocated by bytes_dup(). No-op if bytes are NULL.
static void bytes_undup(const cy_t* const cy, const cy_bytes_t* bytes)
{
    CY_ASSERT(cy != NULL);
    if (&bytes_empty_sentinel != bytes) {
        while (bytes != NULL) {
            CY_ASSERT(bytes->data == ((const void*)(bytes + 1)));
            const cy_bytes_t* const next = bytes->next;
            mem_free(cy, (void*)bytes);
            bytes = next;
        }
    }
}

static size_t bytes_take(const cy_bytes_t** const in, size_t* const in_offset, const size_t limit, byte_t* const out)
{
    size_t taken = 0;
    while ((*in != NULL) && (taken < limit)) {
        while ((*in != NULL) && (*in_offset >= (*in)->size)) {
            *in        = (*in)->next;
            *in_offset = 0;
        }
        if (*in != NULL) {
            CY_ASSERT(((*in)->size == 0) || ((*in)->data != NULL));
            const size_t size = smaller(limit - taken, (*in)->size - *in_offset);
            CY_ASSERT(size > 0);
            if (out != NULL) {
                memcpy(&out[taken], &((const byte_t*)(*in)->data)[*in_offset], size);
            }
            taken += size;
            *in_offset += size;
        }
    }
    return taken;
}

// Copies bytes to the heap in small chunks to reduce fragmentation risks. NULL iff OOM. Use bytes_undup() to undo.
static const cy_bytes_t* bytes_dup(const cy_t* const cy, const cy_bytes_t src)
{
    CY_ASSERT(cy != NULL);
    static const size_t data_per_chunk = BYTES_DUP_CHUNK - sizeof(cy_bytes_t);
    const cy_bytes_t*   in             = &src;
    size_t              in_offset      = 0;
    const cy_bytes_t*   head           = NULL;
    cy_bytes_t*         tail           = NULL;
    while (true) {
        const cy_bytes_t* scan        = in;
        size_t            scan_offset = in_offset;
        const size_t      data_size   = bytes_take(&scan, &scan_offset, data_per_chunk, NULL);
        if (data_size == 0) {
            if (head == NULL) {
                head = &bytes_empty_sentinel;
            }
            break;
        }
        CY_ASSERT(data_size <= data_per_chunk);

        cy_bytes_t* const chunk = (cy_bytes_t*)mem_alloc(cy, sizeof(cy_bytes_t) + data_size);
        if (chunk == NULL) {
            bytes_undup(cy, head);
            return NULL;
        }
        chunk->size = 0;
        chunk->data = (const void*)(chunk + 1);
        chunk->next = NULL;

        if (tail == NULL) {
            head = chunk;
        } else {
            tail->next = chunk;
        }
        tail = chunk;

        chunk->size = bytes_take(&in, &in_offset, data_size, (byte_t*)(chunk + 1));
        CY_ASSERT(chunk->size == data_size);
    }
    return head;
}

// Simply returns the value of the first hit. Useful for existence checks.
static void* wkv_cb_first(const wkv_event_t evt) { return evt.node->value; }

// For debug invariant checking only; linear complexity.
static size_t cavl_count(cy_tree_t* const root)
{
    size_t count = 0;
    for (cy_tree_t* p = cavl2_min(root); p != NULL; p = cavl2_next_greater(p)) {
        count++;
    }
    return count;
}

// SERIALIZATION PRIMITIVES

static byte_t* serialize_u32(byte_t* ptr, const uint32_t value)
{
    for (size_t i = 0; i < 4; i++) {
        *ptr++ = (byte_t)((byte_t)(value >> (i * 8U)) & 0xFFU);
    }
    return ptr;
}
static byte_t* serialize_u40(byte_t* ptr, const uint64_t value)
{
    for (size_t i = 0; i < 5; i++) {
        *ptr++ = (byte_t)((byte_t)(value >> (i * 8U)) & 0xFFU);
    }
    return ptr;
}
static byte_t* serialize_u64(byte_t* ptr, const uint64_t value)
{
    for (size_t i = 0; i < 8; i++) {
        *ptr++ = (byte_t)((byte_t)(value >> (i * 8U)) & 0xFFU);
    }
    return ptr;
}
static uint32_t deserialize_u32(const byte_t* ptr)
{
    uint32_t value = 0;
    for (size_t i = 0; i < 4; i++) {
        value |= ((uint64_t)*ptr++ << (i * 8U));
    }
    return value;
}
static uint64_t deserialize_u40(const byte_t* ptr)
{
    uint64_t value = 0;
    for (size_t i = 0; i < 5; i++) {
        value |= ((uint64_t)*ptr++ << (i * 8U));
    }
    return value;
}
static uint64_t deserialize_u64(const byte_t* ptr)
{
    uint64_t value = 0;
    for (size_t i = 0; i < 8; i++) {
        value |= ((uint64_t)*ptr++ << (i * 8U));
    }
    return value;
}

// =====================================================================================================================
//                                                      BITMAP
// =====================================================================================================================

typedef uint64_t bitmap_t;

#define BITMAP_WORDS(bit_count) (((bit_count) + 63U) / 64U)

static size_t bitmap_footprint(const size_t bit_count) { return BITMAP_WORDS(bit_count) * sizeof(bitmap_t); }

// Initially the bitmap will have all bits cleared.
static bitmap_t* bitmap_new(const cy_t* const cy, const size_t count)
{
    return mem_alloc_zero(cy, bitmap_footprint(count));
}

static void bitmap_set(bitmap_t* const bitmap, const size_t bit) { bitmap[bit / 64U] |= 1ULL << (bit % 64U); }
static void bitmap_clear(bitmap_t* const bitmap, const size_t bit) { bitmap[bit / 64U] &= ~(1ULL << (bit % 64U)); }

static void bitmap_reset(bitmap_t* const bitmap, const size_t bit_count)
{
    if (bitmap != NULL) {
        memset(bitmap, 0, bitmap_footprint(bit_count));
    }
}

static bool bitmap_test(const bitmap_t* const bitmap, const size_t bit)
{
    return (bitmap[bit / 64U] & (1ULL << (bit % 64U))) != 0;
}
static bool bitmap_test_bounded(const bitmap_t* const bitmap, const size_t bit_count, const uintmax_t bit)
{
    return (bit < bit_count) && bitmap_test(bitmap, (size_t)bit);
}

// Find the index of the first set bit. Returns `count` if no bits are set.
static size_t bitmap_clz(const bitmap_t* const bitmap, const size_t bit_count)
{
    if (bitmap != NULL) {
        const size_t words = BITMAP_WORDS(bit_count);
        for (size_t i = 0; i < words; i++) {
            bitmap_t bits = bitmap[i];
            if (i == (words - 1U)) { // Ignore the padding bits of the last word if count is not a multiple of 64.
                const size_t tail = bit_count % 64U;
                if (tail > 0U) {
                    bits &= (1ULL << tail) - 1ULL;
                }
            }
            if (bits != 0U) {
                const size_t first = 63U - clz64(bits & (0ULL - bits));
                const size_t out   = (i * 64U) + first;
                CY_ASSERT(out < bit_count);
                return out;
            }
        }
    }
    return bit_count;
}

// Shift left by the specified number of bits. Newly inserted bits are zeroed. The bit count must be a multiple of 64.
static void bitmap_shift(bitmap_t* const bitmap, const size_t bit_count, const uint64_t amount)
{
    CY_ASSERT((bitmap != NULL) && ((bit_count % 64U) == 0U));
    if (amount >= bit_count) {
        bitmap_reset(bitmap, bit_count);
        return;
    }
    const size_t whole_words = (size_t)(amount / 64U);
    const size_t part_bits   = (size_t)(amount % 64U);
    for (size_t i = BITMAP_WORDS(bit_count); i-- > 0U;) {
        const bitmap_t here  = (i >= whole_words) ? bitmap[i - whole_words] : 0U;
        const bitmap_t carry = (i > whole_words) ? bitmap[i - whole_words - 1U] : 0U;
        bitmap[i]            = (part_bits > 0U) ? ((here << part_bits) | (carry >> (64U - part_bits))) : here;
    }
}

// =====================================================================================================================
//                                                    LIST UTILITIES
// =====================================================================================================================

static bool is_listed(const cy_list_t* const list, const cy_list_member_t* const member)
{
    return (member->next != NULL) || (member->prev != NULL) || (list->head == member);
}

// No effect if not in the list.
static void delist(cy_list_t* const list, cy_list_member_t* const member)
{
    if (member->next != NULL) {
        member->next->prev = member->prev;
    }
    if (member->prev != NULL) {
        member->prev->next = member->next;
    }
    if (list->head == member) {
        list->head = member->next;
    }
    if (list->tail == member) {
        list->tail = member->prev;
    }
    member->next = NULL;
    member->prev = NULL;
    CY_ASSERT((list->head != NULL) == (list->tail != NULL));
}

// If the item is already in the list, it will be delisted first. Can be used for moving to the front.
static void enlist_head(cy_list_t* const list, cy_list_member_t* const member)
{
    delist(list, member);
    CY_ASSERT((member->next == NULL) && (member->prev == NULL));
    CY_ASSERT((list->head != NULL) == (list->tail != NULL));
    member->next = list->head;
    if (list->head != NULL) {
        list->head->prev = member;
    }
    list->head = member;
    if (list->tail == NULL) {
        list->tail = member;
    }
    CY_ASSERT((list->head != NULL) && (list->tail != NULL));
}

#define LIST_MEMBER(ptr, owner_type, owner_field) ((owner_type*)ptr_unbias((ptr), offsetof(owner_type, owner_field)))
static void* ptr_unbias(const void* const ptr, const size_t offset)
{
    return (ptr == NULL) ? NULL : (void*)((char*)ptr - offset);
}

#define LIST_TAIL(list, owner_type, owner_field) LIST_MEMBER((list).tail, owner_type, owner_field)

#define LIST_EMPTY       ((cy_list_t){ .head = NULL, .tail = NULL })
#define LIST_MEMBER_NULL ((cy_list_member_t){ .next = NULL, .prev = NULL })

// =====================================================================================================================
//                                                  MESSAGE BUFFER
// =====================================================================================================================

size_t cy_message_size(const cy_message_t* const msg) { return (msg != NULL) ? msg->vtable->size(msg) : 0; }

size_t cy_message_read(const cy_message_t* const msg, const size_t offset, const size_t size, void* const destination)
{
    return ((msg != NULL) && (msg->vtable != NULL) && (destination != NULL))
             ? msg->vtable->read(msg, offset, size, destination)
             : 0;
}

void cy_message_refcount_inc(cy_message_t* const msg)
{
    if (msg != NULL) {
        CY_ASSERT(msg->refcount > 0);
        msg->refcount++;
    }
}

void cy_message_refcount_dec(cy_message_t* const msg)
{
    if ((msg != NULL) && (msg->vtable != NULL)) {
        CY_ASSERT(msg->refcount > 0);
        msg->refcount--;
        if (msg->refcount == 0) {
            msg->vtable->destroy(msg);
        }
    }
}

static void message_skip(cy_message_t* const msg, const size_t offset)
{
    CY_ASSERT((msg != NULL) && (msg->vtable != NULL) && (msg->vtable->skip != NULL));
    msg->vtable->skip(msg, offset);
}

// =====================================================================================================================
//                                                      FUTURE
// =====================================================================================================================

typedef struct cy_future_vtable_t
{
    bool (*done)(const cy_future_t*);
    cy_err_t (*error)(const cy_future_t*);

    // Invariant: scheduled<=now
    void (*timeout)(cy_future_t*, cy_us_t scheduled, cy_us_t now);

    // Cancellation/finalization/destruction. This function must free the memory (perhaps not immediately).
    // Pre-condition: callback == NULL.
    void (*dispose)(cy_future_t*);
} cy_future_vtable_t;

// For simplicity, the base future provides built-in timeout and key lookup capabilities. This simplifies usage.
struct cy_future_t
{
    cy_tree_t index; // Futures are always indexed. This is the first field for ptr equivalence.
    uint64_t  key;   // Futures indexed on this unique key; the meaning depends on the future type.

    olga_event_t timeout; // Futures can always expire on timeout.
    cy_t*        cy;

    // User-mutable state (via API functions).
    cy_user_context_t    context;
    cy_future_callback_t callback;

    // Immutable.
    const cy_future_vtable_t* vtable;
};

static void* future_new(cy_t* const cy, const cy_future_vtable_t* const vtbl, const size_t derived_size)
{
    CY_ASSERT(derived_size >= sizeof(cy_future_t));
    CY_ASSERT(vtbl != NULL);
    CY_ASSERT((vtbl->done != NULL) && (vtbl->error != NULL) && (vtbl->timeout != NULL) && (vtbl->dispose != NULL));
    cy_future_t* const future = (cy_future_t*)mem_alloc_zero(cy, derived_size);
    if (future != NULL) {
        future->index    = TREE_NULL;
        future->timeout  = OLGA_EVENT_INIT;
        future->cy       = cy;
        future->context  = CY_USER_CONTEXT_EMPTY;
        future->callback = NULL;
        future->vtable   = vtbl;
    }
    return future;
}

// Remember that the user callback may destroy the future!
// The future pointer is thus invalidated after this function; any access counts as use-after-free.
static void future_notify(cy_future_t* const self)
{
    if (self->callback != NULL) {
        self->callback(self);
    }
}

// FUTURE INDEXING

static int32_t future_cavl_compare(const void* const user, const cy_tree_t* const node)
{
    const uint64_t outer = *(const uint64_t*)user;
    const uint64_t inner = ((const cy_future_t*)node)->key;
    return (outer == inner) ? 0 : ((outer > inner) ? +1 : -1);
}

// Returns false if such key already exists (index not modified).
static bool future_index_insert(cy_future_t* const self, cy_tree_t** const index, const uint64_t key)
{
    self->key = key;
    return cavl2_find_or_insert(index, &self->key, future_cavl_compare, &self->index, cavl2_trivial_factory) ==
           &self->index;
}

// MUST be inserted, otherwise UB.
static void future_index_remove(cy_future_t* const self, cy_tree_t** const index)
{
    CY_ASSERT(cavl2_is_inserted(*index, &self->index));
    cavl2_remove(index, &self->index);
}

static cy_future_t* future_index_lookup(cy_tree_t* const index, const uint64_t key)
{
    return (cy_future_t*)cavl2_find(index, &key, future_cavl_compare);
}

static bool future_indexed(const cy_future_t* const self, const cy_tree_t* const index)
{
    return cavl2_is_inserted(index, &self->index);
}

// FUTURE TIMEOUT

static void future_timeout_trampoline(olga_t* const sched, olga_event_t* const event, const cy_us_t now)
{
    (void)sched;
    CY_ASSERT(event->deadline <= now);
    cy_future_t* const self = (cy_future_t*)event->user;
    self->vtable->timeout(self, event->deadline, now);
}

static void future_deadline_arm(cy_future_t* const self, const cy_us_t deadline)
{
    olga_defer(&self->cy->olga, deadline, self, future_timeout_trampoline, &self->timeout);
}

// No effect if not armed (idempotent).
static void future_deadline_disarm(cy_future_t* const self) { olga_cancel(&self->cy->olga, &self->timeout); }

static bool future_deadline_armed(const cy_future_t* const self)
{
    return olga_is_pending(&self->cy->olga, &self->timeout);
}

// FUTURE API

bool     cy_future_done(const cy_future_t* const self) { return self->vtable->done(self); }
cy_err_t cy_future_error(const cy_future_t* const self) { return self->vtable->error(self); }

cy_user_context_t cy_future_context(const cy_future_t* const self) { return self->context; }
void cy_future_context_set(cy_future_t* const self, const cy_user_context_t context) { self->context = context; }

cy_future_callback_t cy_future_callback(const cy_future_t* const self) { return self->callback; }
void                 cy_future_callback_set(cy_future_t* const self, const cy_future_callback_t callback)
{
    const bool was_set = (self->callback != NULL);
    self->callback     = callback;
    if (!was_set && cy_future_done(self)) {
        future_notify(self);
    }
}

void cy_future_destroy(cy_future_t* const self)
{
    if (self != NULL) {
        self->callback = NULL;       // Remember that a future may be destroyed from within its own callback.
        self->vtable->dispose(self); // Will free the memory now or schedule to do it later.
    }
}

// =====================================================================================================================
//                                              READER/WRITER REGISTRY
// =====================================================================================================================

// Refcounted subject writer and reader registries shared between topic subjects and gossip shards.
// Multiple pinned topics may share a subject-ID (non-unique mapping), requiring shared reader/writer handles.
// Gossip shards also share entries across topics that hash to the same shard subject-ID.
// At most one writer_t exists per subject-ID in cy->writers; at most one reader_t per subject-ID in cy->readers.

typedef struct
{
    cy_tree_t            index;    // AVL node, keyed by handle->subject_id.
    size_t               refcount; // Destroyed when zero.
    cy_subject_writer_t* handle;   // Always non-NULL while in the tree.
} writer_t;

typedef struct
{
    cy_tree_t            index;    // AVL node, keyed by handle->subject_id.
    size_t               refcount; // Destroyed when zero.
    cy_subject_reader_t* handle;   // Always non-NULL while in the tree. Extent stored in handle->extent.
} reader_t;

typedef struct
{
    cy_t*    cy;
    uint32_t subject_id;
} writer_factory_context_t;

typedef struct
{
    cy_t*    cy;
    uint32_t subject_id;
    size_t   extent;
} reader_factory_context_t;

static int32_t writer_cavl_compare(const void* const user, const cy_tree_t* const node)
{
    const uint32_t outer = *(const uint32_t*)user;
    const uint32_t inner = ((const writer_t*)node)->handle->subject_id;
    return (outer == inner) ? 0 : ((outer > inner) ? +1 : -1);
}

static int32_t reader_cavl_compare(const void* const user, const cy_tree_t* const node)
{
    const uint32_t outer = *(const uint32_t*)user;
    const uint32_t inner = ((const reader_t*)node)->handle->subject_id;
    return (outer == inner) ? 0 : ((outer > inner) ? +1 : -1);
}

static cy_tree_t* writer_cavl_factory(void* const user)
{
    writer_factory_context_t* const ctx = (writer_factory_context_t*)user;
    cy_t* const                     cy  = ctx->cy;
    writer_t* const                 w   = (writer_t*)mem_alloc_zero(cy, sizeof(writer_t));
    if (w != NULL) {
        w->refcount = 0; // The caller will increment.
        w->handle   = cy->platform->vtable->subject_writer_new(cy->platform, ctx->subject_id);
        if (w->handle == NULL) {
            mem_free(cy, w);
            return NULL;
        }
        w->handle->subject_id = ctx->subject_id;
    }
    return (cy_tree_t*)w;
}

static cy_tree_t* reader_cavl_factory(void* const user)
{
    reader_factory_context_t* const ctx = (reader_factory_context_t*)user;
    cy_t* const                     cy  = ctx->cy;
    reader_t* const                 r   = (reader_t*)mem_alloc_zero(cy, sizeof(reader_t));
    if (r != NULL) {
        r->refcount = 0;
        r->handle   = cy->platform->vtable->subject_reader_new(cy->platform, ctx->subject_id, ctx->extent);
        if (r->handle == NULL) {
            mem_free(cy, r);
            return NULL;
        }
        r->handle->subject_id = ctx->subject_id;
        // Some platforms may revive a tombstoned incumbent whose extent is already larger than requested.
        r->handle->extent = larger(r->handle->extent, ctx->extent);
    }
    return (cy_tree_t*)r;
}

// Find or create a writer for the given subject-ID. Returns NULL on OOM.
static writer_t* writer_acquire(cy_t* const cy, const uint32_t subject_id)
{
    writer_factory_context_t fac = { .cy = cy, .subject_id = subject_id };
    writer_t* const          w =
      (writer_t*)cavl2_find_or_insert(&cy->writers, &subject_id, writer_cavl_compare, &fac, &writer_cavl_factory);
    if (w != NULL) {
        w->refcount++;
    }
    return w;
}

// Decrement refcount; destroy and free when it reaches zero.
static void writer_release(cy_t* const cy, writer_t* const w)
{
    CY_ASSERT((w != NULL) && (w->handle != NULL) && (w->refcount > 0));
    w->refcount--;
    if (w->refcount == 0) {
        cavl2_remove(&cy->writers, &w->index);
        cy->platform->vtable->subject_writer_destroy(cy->platform, w->handle);
        mem_free(cy, w);
    }
}

// Find or create a reader for the given subject-ID. Returns NULL on OOM.
// If an existing reader's extent is too small, it is extended.
static reader_t* reader_acquire(cy_t* const cy, const uint32_t subject_id, const size_t extent)
{
    reader_factory_context_t fac = { .cy = cy, .subject_id = subject_id, .extent = extent };
    reader_t* const          r =
      (reader_t*)cavl2_find_or_insert(&cy->readers, &subject_id, reader_cavl_compare, &fac, &reader_cavl_factory);
    if (r != NULL) {
        r->refcount++;
        if (extent > r->handle->extent) { // Grow extent to accommodate the new user.
            cy->platform->vtable->subject_reader_extent_set(cy->platform, r->handle, extent);
            r->handle->extent = extent;
        }
    }
    return r;
}

static void reader_release(cy_t* const cy, reader_t* const r)
{
    CY_ASSERT((r != NULL) && (r->handle != NULL) && (r->refcount > 0));
    r->refcount--;
    if (r->refcount == 0) {
        cavl2_remove(&cy->readers, &r->index);
        cy->platform->vtable->subject_reader_destroy(cy->platform, r->handle);
        mem_free(cy, r);
    }
}

// No-op if the current extent is sufficient.
static void reader_grow_extent(cy_t* const cy, reader_t* const r, const size_t new_extent)
{
    CY_ASSERT((r != NULL) && (r->handle != NULL) && (r->refcount > 0));
    if (new_extent > r->handle->extent) {
        cy->platform->vtable->subject_reader_extent_set(cy->platform, r->handle, new_extent);
        r->handle->extent = new_extent;
    }
}

// Any message may arrive via unicast instead of its subject, so this must fit the largest message expected by any user.
// Currently, we only increase the extent and leave it at the max. Ideally we should also shrink it when publishers and
// subscribers are destroyed. One way to do it without scanning all of them is to round up the extent of each to a power
// of 2 and keep a count of how many users are at each power-of-2 level (capped 2**32): size_t users_by_extent_pow2[32];
static void unicast_grow_extent(cy_t* const cy, const size_t new_extent)
{
    if (new_extent > cy->unicast_extent) {
        cy->unicast_extent = new_extent;
        cy->platform->vtable->unicast_extent_set(cy->platform, new_extent);
    }
}

// =====================================================================================================================
//                                                      TOPICS
// =====================================================================================================================

// A topic that is only used by pattern subscriptions (like `ins/*/data/>`, without publishers or explicit
// subscriptions) is called implicit. Such topics are automatically retired when they see no traffic and
// no gossips from publishers or receiving subscribers for SESSION_LIFETIME_us.
// This is needed to prevent implicit pattern subscriptions from lingering forever when all publishers are gone.
// See https://github.com/pavel-kirienko/cy/issues/15.
//
// CRDT merge rules, first rule takes precedence:
// - on collision (same subject-ID, different hash):
//     1. winner is older;
//     2. winner has smaller hash.
// - on divergence (same hash, different subject-ID):
//     1. winner is older;
//     2. winner has seen more evictions.
// When a topic is reallocated, it retains its current age.
// Conflict resolution may result in a temporary jitter if it happens to occur near log2(age) integer boundary.
struct cy_topic_t
{
    // All indexes that this topic is a member of. Indexes are very fast log(N) lookup structures.
    cy_tree_t   index_hash; // Hash index handle MUST be the first field.
    cy_tree_t   index_subject_id;
    wkv_node_t* index_name;

    // All lists that this topic is a member of. Lists are used for ordering with fast constant-time insertion/removal.
    cy_list_member_t list_implicit; // Last animated topic is at the head of the list.

    olga_event_t gossip_event;
    uint64_t     gossip_counter; // Reset on init and when CRDT needs repair.
    writer_t*    gossip_writer;  // Refcounted, from cy->writers. Gossip shard writer for this topic.
    reader_t*    gossip_reader;  // Refcounted, from cy->readers. Gossip shard reader for this topic.

    cy_t* cy;

    // The name length is stored in index_name. This string is also NUL-terminated for convenience.
    // We need to store the full name to allow valid references from name substitutions during pattern matching.
    char* name;

    // Whenever a topic conflicts with another one locally, arbitration is performed, and the loser has its
    // eviction counter incremented. The eviction counter is used as a Lamport clock counting the loss events.
    // Higher clock wins because it implies that any lower value is non-viable since it has been known to cause
    // at least one collision anywhere on the network. The counter MUST NOT BE CHANGED without removing the topic
    // from the subject-ID index tree!
    uint32_t evictions;

    // hash = rapidhash(resolved_name). The pin expression (e.g., "#1234") is stripped during name resolution.
    // Pinning is encoded in evictions, not in the hash. See is_pinned().
    uint64_t hash;

    // Event timestamps used for state management.
    cy_us_t ts_origin;   // An approximation of when the topic was first seen on the network.
    cy_us_t ts_animated; // Last time the topic saw activity that prevents it from being retired. Implicit only.

    // Subscriber association set.
    // The set of remote-IDs that confirm reception of reliable multicast publications on this topic.
    // TODO there should be a limit on the number of associations to prevent DoS; if the limit is reached,
    //   new associations are rejected until some existing ones are evicted for inactivity.
    //   The limit should be large enough to allow real use cases but small enough to prevent DoS;
    //   ~500 might be a reasonable default.
    byte_t     assoc_slack_limit; // Subscriber considered unresponsive if misses this many consecutive deliveries.
    size_t     assoc_count;
    cy_tree_t* assoc_by_remote_id;

    // Publisher-related states.
    //
    // The tag counter is random-initialized when topic created, then incremented with each publish.
    //
    // The subject writer is created lazily when the application attempts to publish on the topic;
    // same-subject reallocations retain it to avoid losing transport-related states, whatever they may be (e.g., the
    // transfer-ID counter etc, depending on the transport implementation).
    // When the topic moves to another subject, the old writer is destroyed unless we take over an occupied subject-ID
    // and inherit the displaced topic's existing writer; otherwise the new writer is created on the next publication.
    uint64_t   pub_tag_baseline; // Randomly chosen once when topic created.
    uint64_t   pub_seqno;        // Grows from zero, added to the tag baseline to obtain the tag.
    cy_us_t    pub_deadline_max; // The latest deadline of all reliable messages so far, incl. the completed ones.
    size_t     pub_count;        // Number of active advertisements; counted for garbage collection.
    writer_t*  pub_writer;       // Refcounted, from cy->writers. NULL until first publish (lazy).
    cy_tree_t* pub_futures_by_tag;

    // Similar to publish futures but referencing request_future_t.
    cy_tree_t* request_futures_by_tag;

    // Ack records left behind by destroyed request futures to answer retransmitted reliable responses.
    // Ordered by dead_at: re-headed only at handoff and never touched afterward, so a tail sweep is exact.
    cy_tree_t* request_acks_by_tag;
    cy_list_t  request_acks_by_expiry;

    // Subscriber-related states.
    //
    // The subject reader exists only as long as there are active subscriptions to avoid unrelated traffic.
    // If the topic needs to be moved to a different subject, the old reader is destroyed and a new one is created;
    // if the new one fails to create, sub_reader may tentatively be NULL even with non-empty couplings, which will
    // prompt the library to attempt recovery by creating a new reader on the next opportunity. This eager logic is
    // the opposite of the lazy treatment of subject writers.
    struct cy_topic_coupling_t* couplings;
    reader_t*                   sub_reader; // Refcounted, from cy->readers. NULL unless couplings exist (eager).
    cy_tree_t*                  sub_index_dedup_by_remote_id;
    cy_list_t                   sub_list_dedup_by_recency;

    // User context for application-specific use, such as linking it with external data.
    cy_user_context_t user_context;
};

#if CY_CONFIG_TRACE

// A human-friendly representation of the topic for logging and diagnostics.
typedef struct
{
    char str[CY_TOPIC_NAME_MAX + 32];
} topic_repr_t;
static topic_repr_t topic_repr(const cy_topic_t* const topic)
{
    CY_ASSERT(topic != NULL);
    topic_repr_t   out  = { 0 };
    const cy_str_t name = cy_topic_name(topic);
    (void)snprintf(out.str,
                   sizeof(out.str),
                   "T%016jx@S%08jx'%.*s'",
                   (uintmax_t)topic->hash,
                   (uintmax_t)topic_subject_id(topic),
                   STRFMT_ARG(name));
    return out;
}

#endif

// Topics are never destroyed synchronously to avoid potential state loss in the platform layer if the application
// publishes and/or subscribes intermittently. Instead, once all publishers and subscribers are gone, the topic
// is demoted to implicit, and will be eventually retired in retire_expired_implicit_topics().
static void topic_destroy(cy_topic_t* const topic);

// Models the interest of a remote subscriber in data that we publish on a topic.
// Entries survive as long as we receive acks from the remote, allowing some configurable consecutive loss slack.
//
// This DOES NOT represent deliverability of any particular message, but rather represents the EXPECTATION that
// future messages on this topic will likely be acknowledged by this remote. One practical implication is that given
// multiple pending deliveries, the association may survive as long as at least one of them is acknowledged.
//
// The slack counter tracks the number of missed acks. In other works a related concept may be referred to as
// "suspicion", e.g., SWIM extensions. When it exceeds the limit, the association is considered
// unresponsive and is removed. In the simple scenario with one pending delivery (future) at a time, it would
// simply be reset to zero on every received ack. However, when concurrent deliveries (futures) are involved,
// there exists a race condition that requires separate handling. Suppose we have pending publications A and B:
//
//     A published with tag a.
//     B published with tag b.
//     ACK arrives for B, the future is finalized. The slack is reset to zero.
//     ACK fails to arrive for A, the future is finalized with timeout. The slack is incremented (incorrectly).
//
// The issue here is that the remote is actually reachable because B made it through, and since A came earlier,
// its failure to reach the remote is a worse predictor of the remote's reachability in the future;
// yet the naive approach will penalize the association for its unreachability *in the past*.
// To avoid this, the slack adjustment logic must model the publication ordering in some way.
//
// There are various ways to do that: we could compare the tags (which are strictly increasing by one per message)
// and ensure that only the future with the latest tag value can update the slack,
// or we could reset the slack on ACK not to zero but to the negated current number of pending deliveries at
// the time of ACK arrival, and make every future unconditionally increment the slack upon finalization.
typedef struct
{
    cy_tree_t index_remote_id;

    uint64_t             remote_id;
    cy_unicast_context_t unicast_ctx; // For unicast deliveries (as an alternative to multicast), updated regularly.
    cy_us_t              last_seen;   // Not used for eviction, only for diagnostics and possibly API exposure.

    // States related to lifecycle management / eviction.
    size_t   pending_count; // The association cannot be removed unless zero to avoid dangly pointers.
    size_t   slack;
    uint64_t seqno_witness;
} association_t;

typedef struct
{
    cy_topic_t* topic;
    uint64_t    remote_id;
} association_factory_context_t;

static int32_t association_cavl_compare(const void* const user, const cy_tree_t* const node)
{
    const uint64_t outer = *(const uint64_t*)user;
    const uint64_t inner = ((const association_t*)node)->remote_id;
    return (outer == inner) ? 0 : ((outer > inner) ? +1 : -1);
}

static void association_forget(cy_topic_t* const topic, association_t* const assoc)
{
    cy_t* const cy = topic->cy;
    CY_ASSERT(cavl2_is_inserted(topic->assoc_by_remote_id, &assoc->index_remote_id));
    cavl2_remove(&topic->assoc_by_remote_id, &assoc->index_remote_id);
    topic->assoc_count--;
    CY_TRACE(cy, "⛓🗑 %s N%016jx count=%zu", topic_repr(topic).str, (uintmax_t)assoc->remote_id, topic->assoc_count);
    mem_free(cy, assoc);
}

// The last seen and unicast context need to be set by the caller afterward.
static cy_tree_t* association_cavl_factory(void* const user)
{
    association_factory_context_t* const ctx   = (association_factory_context_t*)user;
    cy_topic_t* const                    topic = ctx->topic;
    cy_t* const                          cy    = topic->cy;
    association_t* const                 assoc = (association_t*)mem_alloc_zero(cy, sizeof(association_t));
    if (assoc != NULL) {
        assoc->remote_id     = ctx->remote_id;
        assoc->last_seen     = BIG_BANG;
        assoc->pending_count = 0;
        assoc->slack         = 0;
        assoc->seqno_witness = 0; // Will be updated by the caller.
        topic->assoc_count++;
        CY_TRACE(
          cy, "⛓✨ %s N%016jx count=%zu", topic_repr(topic).str, (uintmax_t)assoc->remote_id, topic->assoc_count);
    }
    return (cy_tree_t*)assoc;
}

// Given an array of association pointers sorted by remote-ID, locate the pointer pointing to the association with
// the given remote-ID or the position where it should be inserted if not found.
static size_t association_bisect(association_t* const* const assoc, const size_t count, const uint64_t remote_id)
{
    CY_ASSERT((assoc != NULL) || (count == 0));
    size_t lo = 0;
    size_t hi = count;
    while (lo < hi) {
        const size_t mid = lo + ((hi - lo) / 2U);
        CY_ASSERT(assoc[mid] != NULL);
        if (assoc[mid]->remote_id < remote_id) {
            lo = mid + 1U;
        } else {
            hi = mid;
        }
    }
    return lo;
}

// For each topic we are subscribed to, there is a single subscriber root.
// The application can create an arbitrary number of subscribers per topic, which all go under the same root.
// If pattern subscriptions are used, a single root may match multiple topics; the matching is tracked using
// the coupling objects.
//
// One interesting property of this design is that the application may create multiple subscribers matching the same
// topic, each with possibly different parameters. The library attempts to resolve this conflict by merging the
// parameters using simple heuristics.
typedef struct subscriber_root_t
{
    wkv_node_t* index_name;
    wkv_node_t* index_pattern; // NULL if this is a verbatim subscriber.

    cy_t*                cy;
    struct subscriber_t* head; // New subscribers are inserted at the head of the list.

    bool needs_scouting;
} subscriber_root_t;

// A single topic may match multiple names if patterns are used.
// Each instance holds a pointer to the corresponding subscriber root and a pointer to the next match for this topic.
typedef struct cy_topic_coupling_t
{
    subscriber_root_t*          root;
    struct cy_topic_coupling_t* next;

    size_t            substitution_count; // The size of the following substitutions flex array.
    cy_substitution_t substitutions[];
} cy_topic_coupling_t;

static int32_t cavl_comp_topic_hash(const void* const user, const cy_tree_t* const node)
{
    const uint64_t          outer = *(uint64_t*)user;
    const cy_topic_t* const inner = CAVL2_TO_OWNER(node, cy_topic_t, index_hash);
    if (outer == inner->hash) {
        return 0;
    }
    return (outer > inner->hash) ? +1 : -1;
}

static int32_t cavl_comp_topic_subject_id(const void* const user, const cy_tree_t* const node)
{
    const uint32_t outer = *(const uint32_t*)user;
    const uint32_t inner = topic_subject_id(CAVL2_TO_OWNER(node, cy_topic_t, index_subject_id));
    if (outer == inner) {
        return 0;
    }
    return (outer > inner) ? +1 : -1;
}

// A topic is pinned when its eviction counter is in the reserved range [EVICTIONS_PINNED_MIN, UINT32_MAX].
// Pinning is encoded in evictions rather than in the hash, so the hash always reflects the topic name.
static bool is_pinned(const uint32_t evictions) { return evictions >= EVICTIONS_PINNED_MIN; }

static int_fast8_t topic_lage(const cy_topic_t* const topic, const cy_us_t now)
{
    return log2_floor((uint64_t)later(0, (now - topic->ts_origin) / MEGA));
}

// CRDT merge operator on the topic log-age. Shift ts_origin into the past if needed.
static void topic_merge_lage(cy_topic_t* const topic, const cy_us_t now, const int_fast8_t r_lage)
{
    topic->ts_origin = sooner(topic->ts_origin, now - lage_to_us(r_lage));
}

// This comparator is only applicable on subject-ID allocation conflicts. As such, hashes must be different.
static bool left_wins(const cy_topic_t* const left, const cy_us_t now, const int_fast8_t r_lage, const uint64_t r_hash)
{
    CY_ASSERT(left->hash != r_hash);
    const int_fast8_t l_lage = topic_lage(left, now);
    return (l_lage != r_lage) ? (l_lage > r_lage) : left->hash < r_hash; // older topic wins
}

// A first-principles check to see if the topic is implicit. Scans all couplings, slow.
static bool topic_validate_is_implicit(const cy_topic_t* const topic)
{
    if (topic->pub_count > 0) {
        return false;
    }
    const cy_topic_coupling_t* cpl = topic->couplings;
    while (cpl != NULL) {
        if (cpl->root->index_pattern == NULL) {
            return false; // This is a verbatim subscription, so the topic is not implicit.
        }
        cpl = cpl->next;
    }
    return true;
}

static bool is_implicit(const cy_topic_t* const topic)
{
    return is_listed(&topic->cy->list_implicit, &topic->list_implicit);
}

static void topic_sync_subject_reader(cy_topic_t* const topic);
static void topic_decouple_subscriber_root(cy_topic_t* const topic, const subscriber_root_t* const root);

static void unschedule_gossip(cy_topic_t* const topic);
static void schedule_gossip_periodic(cy_topic_t* const topic, const cy_us_t now, const bool suppressed);
static void schedule_gossip_urgent(cy_topic_t* const topic, const cy_us_t now);

// Move the topic to the head of the list of implicit topics; the oldest one will be eventually pushed to the tail.
// The list must be ordered by ts_animated, so message timestamps are not used because they may be out of order.
static void implicit_enlist(cy_topic_t* const topic)
{
    topic->ts_animated = cy_now(topic->cy);
    enlist_head(&topic->cy->list_implicit, &topic->list_implicit);
}

// Automatically adds/removes it into the implicit list as needed, and manages gossiping commencement.
static void topic_sync_implicit(cy_topic_t* const topic)
{
    const bool implicit = topic_validate_is_implicit(topic);
    if (implicit != is_implicit(topic)) { // do not enlist if already there to avoid moving it
        if (implicit) {
            implicit_enlist(topic);
            unschedule_gossip(topic);
            CY_TRACE(topic->cy, "🧛 %s demoted to implicit", topic_repr(topic).str);
        } else {
            delist(&topic->cy->list_implicit, &topic->list_implicit);
            schedule_gossip_urgent(topic, cy_now(topic->cy));
            CY_TRACE(topic->cy, "🧛 %s promoted to explicit", topic_repr(topic).str);
        }
    }
    CY_ASSERT(implicit == is_implicit(topic));
}

// Without local subscribers the network activity is ignored, otherwise the remotes could keep unused topics forever.
static void implicit_animate(cy_topic_t* const topic)
{
    if (is_implicit(topic) && (topic->couplings != NULL)) {
        implicit_enlist(topic);
    }
}

// Retires at most one at every call.
static void retire_expired_implicit_topics(cy_t* const cy, const cy_us_t now)
{
    cy_topic_t* const topic = LIST_TAIL(cy->list_implicit, cy_topic_t, list_implicit);
    if (topic != NULL) {
        CY_ASSERT(is_implicit(topic) && topic_validate_is_implicit(topic));
        if ((topic->ts_animated + SESSION_LIFETIME_us) < now) {
            CY_TRACE(cy, "⚰️ %s", topic_repr(topic).str);
            // Expiration may occur while pattern subscribers are still alive, so we have to detach
            // all couplings first to preserve subscriber invariants expected by topic_destroy().
            while (topic->couplings != NULL) {
                topic_decouple_subscriber_root(topic, topic->couplings->root);
            }
            topic_destroy(topic);
        }
    }
}

static uint32_t topic_subject_id_impl(const uint64_t hash, const uint64_t evictions, const uint32_t subject_id_modulus)
{
    if (is_pinned((uint32_t)evictions)) {
        // Pinned: subject-ID = UINT32_MAX - evictions, in [0, CY_SUBJECT_ID_PINNED_MAX].
        return (uint32_t)(UINT32_MAX - (uint32_t)evictions);
    }
    CY_ASSERT(subject_id_modulus > 0);
    CY_ASSERT(evictions <= UINT32_MAX);
    const uint64_t h = hash % subject_id_modulus;
    const uint64_t e = evictions % subject_id_modulus;
    const uint64_t subject_id =
      CY_SUBJECT_ID_PINNED_MAX + 1ULL + ((h + ((e * e) % subject_id_modulus)) % subject_id_modulus);
    CY_ASSERT((subject_id > CY_SUBJECT_ID_PINNED_MAX) && (subject_id <= CY_SUBJECT_ID_MAX(subject_id_modulus)));
    CY_ASSERT(subject_id <= UINT32_MAX);
    return (uint32_t)subject_id;
}

static uint32_t topic_subject_id(const cy_topic_t* const topic)
{
    CY_ASSERT(topic != NULL);
    return topic_subject_id_impl(topic->hash, topic->evictions, topic->cy->platform->subject_id_modulus);
}

static uint32_t topic_gossip_shard_subject_id(const cy_t* const cy, const uint64_t topic_hash)
{
    // Gossip shard subjects are located between the max valid subject-ID and the broadcast subject-ID.
    const uint32_t shard_index = (uint32_t)(topic_hash % (uint64_t)cy->gossip_shard_count);
    const uint32_t subject_id  = CY_SUBJECT_ID_MAX(cy->platform->subject_id_modulus) + 1U + shard_index;
    CY_ASSERT(subject_id > CY_SUBJECT_ID_MAX(cy->platform->subject_id_modulus));
    CY_ASSERT(subject_id < cy->broad_reader->subject_id);
    CY_ASSERT(cy->broad_reader->subject_id == cy->broad_writer->subject_id);
    return subject_id;
}

// This will only search through topics that have auto-assigned subject-IDs;
// i.e., pinned topics will not be found by this function.
static cy_topic_t* topic_find_by_subject_id(const cy_t* const cy, const uint32_t subject_id)
{
    cy_topic_t* const topic = CAVL2_TO_OWNER(
      cavl2_find(cy->topics_by_subject_id, &subject_id, &cavl_comp_topic_subject_id), cy_topic_t, index_subject_id);
    CY_ASSERT((topic == NULL) || (topic_subject_id(topic) == subject_id));
    return topic;
}

// Subject writers are created lazily via the writer registry and retained across same-subject reallocations.
// This avoids state loss on the platform side if the application opts to publish intermittently.
static cy_err_t topic_sync_subject_writer(cy_topic_t* const topic)
{
    if (topic->pub_writer == NULL) {
        topic->pub_writer = writer_acquire(topic->cy, topic_subject_id(topic));
        if (topic->pub_writer == NULL) {
            return CY_ERR_MEMORY;
        }
    }
    return CY_OK;
}

static size_t subscription_extent_w_overhead(const cy_topic_t* const topic);

// If subscribers exist but there is no subject reader, this function will acquire one from the reader registry.
// Similarly, if no subscribers exist but there is a subject reader, it will be released.
// We cannot keep an unused reader alive because it will feed data from the network which may be disruptive.
static void topic_sync_subject_reader(cy_topic_t* const topic)
{
    cy_t* const    cy         = topic->cy;
    const uint32_t subject_id = topic_subject_id(topic);
    if ((topic->couplings != NULL) && (topic->sub_reader == NULL)) { // A subject reader is needed but missing!
        const size_t extent = subscription_extent_w_overhead(topic);
        CY_ASSERT(extent >= HEADER_BYTES);
        topic->sub_reader = reader_acquire(cy, subject_id, extent);
        CY_TRACE(topic->cy,
                 "🗞️ %s S%08jx extent=%zu result=%p",
                 topic_repr(topic).str,
                 (uintmax_t)subject_id,
                 extent,
                 (void*)topic->sub_reader);
        if (topic->sub_reader == NULL) {
            ON_ASYNC_ERROR(cy, topic, CY_ERR_MEMORY);
        }
    }
    CY_ASSERT((topic->sub_reader == NULL) || (topic->sub_reader->handle->subject_id == subject_id));
    if ((topic->couplings == NULL) && (topic->sub_reader != NULL)) { // No longer needed.
        reader_release(cy, topic->sub_reader);
        topic->sub_reader = NULL;
    }
}

// This function will schedule all affected topics for gossip, including the one that is being moved.
// If this is undesirable, the caller can restore the next gossip time after the call.
//
// The complexity is O(N log(N)) where N is the number of local topics. This is because we have to search the AVL
// index tree on every iteration, and there may be as many iterations as there are local topics in the theoretical
// worst case. The amortized worst case is only O(log(N)) because the topics are sparsely distributed thanks to the
// topic hash function.
//
// The subject reader is recovered eagerly; when that fails, it will be retried on every opportunity.
// The subject writer is recovered lazily, when the application tries to publish again.
//
// The reader/writer registry ensures at most one platform handle per subject-ID via refcounting.
// When one topic displaces another, the registry handles the transition: the winner acquires first
// (incrementing refcount), then the loser releases (decrementing), so the platform handle survives.
//
// NOLINTNEXTLINE(*-no-recursion)
static void topic_allocate(cy_topic_t* const topic, const uint32_t new_evictions, const cy_us_t now)
{
    cy_t* const cy = topic->cy;
#if CY_CONFIG_TRACE
    CY_TRACE(cy,
             "🔍 %s evict=%ju->%ju lage=%+jd reader=%p writer=%p couplings=%p",
             topic_repr(topic).str,
             (uintmax_t)topic->evictions,
             (uintmax_t)new_evictions,
             (intmax_t)topic_lage(topic, now),
             (void*)topic->sub_reader,
             (void*)topic->pub_writer,
             (void*)topic->couplings);
#endif

    const uint32_t old_sid = topic_subject_id(topic);

    // We're not allowed to alter the eviction counter as long as the topic remains in the tree! So we remove it first.
    // We use _if() version because the topic is not in the index if it's new or if we're re-entering recursively.
    cavl2_remove_if(&cy->topics_by_subject_id, &topic->index_subject_id);

    // Pinned topics are not inserted into the subject-ID index because multiple topics may legitimately share a pinned
    // subject-ID. Their reader/writer are shared through the refcounted registry. No collision detection is needed.
    if (is_pinned(new_evictions)) {
        if (topic->sub_reader != NULL) {
            reader_release(cy, topic->sub_reader);
            topic->sub_reader = NULL;
        }
        if (topic->pub_writer != NULL) {
            writer_release(cy, topic->pub_writer);
            topic->pub_writer = NULL;
        }
        topic->evictions = new_evictions;
        topic_sync_subject_reader(topic);
        schedule_gossip_urgent(topic, now);
        diag_topic_reallocated(topic);
        return;
    }

    // This mirrors the formal specification of AllocateTopic(t, topics) given in Core.tla.
    const uint32_t    new_sid = topic_subject_id_impl(topic->hash, new_evictions, cy->platform->subject_id_modulus);
    cy_topic_t* const that    = CAVL2_TO_OWNER(
      cavl2_find(cy->topics_by_subject_id, &new_sid, &cavl_comp_topic_subject_id), cy_topic_t, index_subject_id);
    CY_ASSERT((that == NULL) || (topic->hash != that->hash)); // This would mean that we inserted the same topic twice
    const bool same_subject = new_sid == old_sid;
    const bool victory      = (that == NULL) || left_wins(topic, now, topic_lage(that, now), that->hash);

#if CY_CONFIG_TRACE
    if (that != NULL) {
        CY_TRACE(cy,
                 "🎲 T%016jx@S%08jx %s T%016jx@S%08jx",
                 (uintmax_t)topic->hash,
                 (uintmax_t)new_sid,
                 victory ? "wins 👑 over" : "loses 💀 to",
                 (uintmax_t)that->hash,
                 (uintmax_t)topic_subject_id(that));
    }
#endif

    if (victory) { // Allocation done. Every affected topic will end up here eventually.
        // Release old handles only for the subject we're leaving.
        CY_ASSERT((topic->sub_reader == NULL) || (topic->sub_reader->handle->subject_id == old_sid));
        CY_ASSERT((topic->pub_writer == NULL) || (topic->pub_writer->handle->subject_id == old_sid));
        if (!same_subject && (topic->sub_reader != NULL)) {
            CY_ASSERT(topic->couplings != NULL);
            reader_release(cy, topic->sub_reader);
            topic->sub_reader = NULL;
        }
        if (!same_subject && (topic->pub_writer != NULL)) {
            writer_release(cy, topic->pub_writer);
            topic->pub_writer = NULL;
        }

        if (that != NULL) {
            cavl2_remove(&cy->topics_by_subject_id, &that->index_subject_id);
            CY_ASSERT(topic->pub_writer == NULL);
            topic->pub_writer = that->pub_writer; // Preserve transport state for the winning subject, if any.
            that->pub_writer  = NULL;
        }

        // Re-insert into the subject-ID index; this must succeed because we just removed the old one from the index.
        topic->evictions             = new_evictions;
        const cy_topic_t* const self = CAVL2_TO_OWNER(cavl2_find_or_insert(&cy->topics_by_subject_id,
                                                                           &new_sid,
                                                                           &cavl_comp_topic_subject_id,
                                                                           &topic->index_subject_id,
                                                                           &cavl2_trivial_factory),
                                                      cy_topic_t,
                                                      index_subject_id);
        CY_ASSERT(self == topic);
        (void)self;

        // The subject reader, if needed, must be acquired eagerly from the registry.
        // If 'that' still holds its handles, the registry refcount keeps the platform handle alive.
        topic_sync_subject_reader(topic);

        // Ensure the change is announced to the network.
        // Per the model, every change to subject-ID occupation MUST be broadcast to reveal collisions.
        schedule_gossip_urgent(topic, now);
        diag_topic_reallocated(topic);

        // Re-allocate the defeated topic with incremented eviction counter.
        // Its writer, if transferred above, is cleared here so the recursive call won't destroy it.
        if (that != NULL) {
            if (that->sub_reader != NULL) {
                reader_release(cy, that->sub_reader);
                that->sub_reader = NULL;
            }
            topic_allocate(that, that->evictions + 1U, now);
        }
    } else {
        // This is a tail call when tracing is disabled so we assume it to be optimized as such.
        // Still, a better solution is to refactor this into a loop to avoid dependency on the optimization.
        topic_allocate(topic, new_evictions + 1U, now);
    }

#if CY_CONFIG_TRACE
    CY_TRACE(cy,
             "🔎 %s evict=%ju lage=%+jd sub_reader=%p",
             topic_repr(topic).str,
             (uintmax_t)topic->evictions,
             (intmax_t)topic_lage(topic, now),
             (void*)topic->sub_reader);
#endif
}

static void* wkv_cb_couple_new_topic(const wkv_event_t evt);

// UB if the topic under this name already exists.
// out_topic may be NULL if the reference is not immediately needed (it can be found later via indexes).
// The log-age is -1 for newly created topics, as opposed to auto-subscription on pattern match,
// where the lage is taken from the gossip message.
// The matching pattern subscribers are coupled automatically. Other topics are not affected on failure.
static cy_err_t topic_new(cy_t* const        cy,
                          cy_topic_t** const out_topic,
                          const cy_str_t     resolved_name,
                          const uint64_t     hash,
                          const uint32_t     evictions,
                          const int_fast8_t  lage)
{
    if (out_topic != NULL) {
        *out_topic = NULL;
    }
    if ((resolved_name.len == 0) || (resolved_name.len > CY_TOPIC_NAME_MAX)) {
        return CY_ERR_NAME;
    }
    cy_topic_t* const topic = mem_alloc_zero(cy, sizeof(cy_topic_t));
    if (topic == NULL) {
        return CY_ERR_MEMORY;
    }
    cy_err_t err            = CY_ERR_MEMORY;
    topic->index_hash       = TREE_NULL;
    topic->index_subject_id = TREE_NULL;
    topic->index_name       = NULL;
    topic->list_implicit    = LIST_MEMBER_NULL;
    topic->gossip_writer    = NULL;
    topic->gossip_reader    = NULL;
    topic->couplings        = NULL;

    topic->cy   = cy;
    topic->name = mem_alloc(cy, resolved_name.len + 1);
    if (topic->name == NULL) {
        goto fail;
    }
    memcpy(topic->name, resolved_name.str, resolved_name.len);
    topic->name[resolved_name.len] = '\0';

    topic->evictions = evictions;
    topic->hash      = hash;

    const cy_us_t now = cy_now(cy);
    topic->ts_origin  = now - lage_to_us(lage);

    topic->assoc_slack_limit  = 2;
    topic->assoc_count        = 0;
    topic->assoc_by_remote_id = NULL;

    topic->sub_reader                   = NULL;
    topic->sub_index_dedup_by_remote_id = NULL;
    topic->sub_list_dedup_by_recency    = LIST_EMPTY;

    topic->pub_tag_baseline   = cy->platform->vtable->random(cy->platform);
    topic->pub_seqno          = 0;
    topic->pub_deadline_max   = 0;
    topic->pub_count          = 0;
    topic->pub_writer         = NULL;
    topic->pub_futures_by_tag = NULL;

    topic->request_futures_by_tag = NULL;
    topic->request_acks_by_tag    = NULL;
    topic->request_acks_by_expiry = LIST_EMPTY;

    topic->user_context = CY_USER_CONTEXT_EMPTY;

    // Insert the new topic into the name and hash indexes.
    topic->index_name = wkv_set(&cy->topics_by_name, resolved_name);
    if (topic->index_name == NULL) {
        goto fail;
    }
    if (topic->index_name->value != NULL) {
        topic->index_name = NULL; // The node belongs to an existing topic, we must not alter it.
        err               = CY_ERR_NAME;
        goto fail;
    }
    topic->index_name->value = topic;
    const cy_tree_t* const res_tree =
      cavl2_find_or_insert(&cy->topics_by_hash, &topic->hash, &cavl_comp_topic_hash, topic, &cavl2_trivial_factory);
    if (res_tree != &topic->index_hash) {
        err = CY_ERR_NAME;
        goto fail;
    }

    // Allocate the gossip shard writer/reader from the registry. All topics gossip, including pinned ones.
    topic->gossip_event          = OLGA_EVENT_INIT;
    const uint32_t shard_subject = topic_gossip_shard_subject_id(cy, topic->hash);
    topic->gossip_writer         = writer_acquire(cy, shard_subject);
    if (topic->gossip_writer == NULL) {
        goto fail;
    }
    topic->gossip_reader = reader_acquire(cy, shard_subject, CY_AUX_SUBJECT_EXTENT);
    if (topic->gossip_reader == NULL) {
        goto fail;
    }

    // Initially, all topics are considered implicit until proven otherwise. See topic_sync_implicit().
    implicit_enlist(topic);

    // Route the topic-owned name to keep the substitutions stable; resolved_name may be stack-allocated.
    if (NULL != wkv_route(&cy->subscribers_by_pattern, cy_topic_name(topic), topic, wkv_cb_couple_new_topic)) {
        goto fail;
    }

    // This must be the last step because the displacement of other topics cannot be undone on failure.
    // Allocate a subject-ID for the topic. For pinned topics, topic_allocate handles the early return
    // (no subject-ID index insertion since multiple pinned topics may share a subject-ID).
    // For non-pinned topics, this may displace another local topic through collision arbitration.
    topic_allocate(topic, topic->evictions, now);
    if (out_topic != NULL) {
        *out_topic = topic;
    }
    diag_topic_created(topic);
    CY_TRACE(cy, "✨ %s topic_count=%zu", topic_repr(topic).str, cavl_count(cy->topics_by_hash));
    (void)cavl_count; // Suppress unused function warning when tracing is disabled.
    return CY_OK;

fail:
    while (topic->couplings != NULL) {
        cy_topic_coupling_t* const cpl = topic->couplings;
        topic->couplings               = cpl->next;
        mem_free(cy, cpl);
    }
    delist(&cy->list_implicit, &topic->list_implicit);
    if (topic->gossip_reader != NULL) {
        reader_release(cy, topic->gossip_reader);
    }
    if (topic->gossip_writer != NULL) {
        writer_release(cy, topic->gossip_writer);
    }
    cavl2_remove_if(&cy->topics_by_hash, &topic->index_hash);
    if ((topic->index_name != NULL) && (topic->index_name->value == topic)) {
        topic->index_name->value = NULL;
        wkv_del(&cy->topics_by_name, topic->index_name);
        topic->index_name = NULL;
    }
    mem_free(cy, topic->name);
    topic->name = NULL;
    mem_free(cy, topic);
    return err;
}

// Create a new coupling between a topic and a subscriber. Allocates new memory for the coupling, which may fail.
// Don't forget topic_sync_subject_reader() afterward if necessary. The substitutions must outlive the topic.
static cy_err_t topic_couple(cy_topic_t* const         topic,
                             subscriber_root_t* const  subr,
                             const size_t              substitution_count,
                             const wkv_substitution_t* substitutions)
{
#if CY_CONFIG_TRACE
    char subr_name[CY_TOPIC_NAME_MAX + 1];
    wkv_get_key(&topic->cy->subscribers_by_name, subr->index_name, subr_name);
    CY_TRACE(topic->cy, "🔗 %s <=> '%s' substitutions=%zu", topic_repr(topic).str, subr_name, substitution_count);
#endif
    // Allocate the new coupling object with the substitutions flex array.
    // Each topic keeps its own couplings because the sets of subscription names and topic names are orthogonal.
    cy_topic_coupling_t* const cpl = (cy_topic_coupling_t*)mem_alloc_zero(
      topic->cy, sizeof(cy_topic_coupling_t) + (substitution_count * sizeof(cy_substitution_t)));
    if (cpl != NULL) {
        cpl->root               = subr;
        cpl->next               = topic->couplings;
        topic->couplings        = cpl;
        cpl->substitution_count = substitution_count;
        // When we copy the substitutions, we assume that the lifetime of the substituted string segments is at least
        // the same as the lifetime of the topic, which is true because the substitutions point into the topic name
        // string, which is part of the topic object.
        const wkv_substitution_t* s = substitutions;
        for (size_t i = 0U; s != NULL; i++) {
            CY_ASSERT(i < cpl->substitution_count);
            cpl->substitutions[i] = (cy_substitution_t){ .str = s->str, .ordinal = s->ordinal };
            s                     = s->next;
        }
        topic_sync_implicit(topic);
    }
    return (cpl == NULL) ? CY_ERR_MEMORY : CY_OK;
}

// Returns non-NULL on OOM.
static void* wkv_cb_couple_new_topic(const wkv_event_t evt)
{
    cy_topic_t* const        topic = (cy_topic_t*)evt.context;
    subscriber_root_t* const subr  = (subscriber_root_t*)evt.node->value;
    const cy_err_t           res   = topic_couple(topic, subr, evt.substitution_count, evt.substitutions);
    return (0 == res) ? NULL : "";
}

static cy_err_t topic_ensure(cy_t* const cy, cy_topic_t** const out_topic, const cy_resolved_t resolved)
{
    if (out_topic != NULL) {
        *out_topic = NULL;
    }
    cy_topic_t* topic = cy_topic_find_by_name(cy, resolved.name);
    if (topic == NULL) {
        const uint64_t hash = rapidhash(resolved.name.str, resolved.name.len);
        const uint32_t evictions =
          (resolved.pin <= CY_SUBJECT_ID_PINNED_MAX) ? (UINT32_MAX - (uint32_t)resolved.pin) : 0U;
        const cy_err_t res = topic_new(cy, &topic, resolved.name, hash, evictions, LAGE_MIN);
        if (res != CY_OK) {
            return res;
        }
    }
    if (out_topic != NULL) {
        *out_topic = topic;
    }
    return CY_OK;
}

// If there is a pattern subscriber matching the name of this topic, attempt to create a new subscription.
// If a new subscription is created, the new topic will be returned.
static cy_topic_t* topic_subscribe_if_matching(cy_t* const       cy,
                                               const cy_str_t    resolved_name,
                                               const uint64_t    hash,
                                               const uint32_t    evictions,
                                               const int_fast8_t lage)
{
    CY_ASSERT((cy != NULL) && (resolved_name.str != NULL));
    if ((resolved_name.len == 0) || (name_normalized_len(resolved_name) != resolved_name.len) ||
        !name_is_verbatim(resolved_name) || (rapidhash(resolved_name.str, resolved_name.len) != hash)) {
        return NULL; // Ensure the remote is not trying to feed us a bad name.
    }
    if (NULL == wkv_route(&cy->subscribers_by_pattern, resolved_name, NULL, wkv_cb_first)) {
        return NULL; // No match.
    }
    CY_TRACE(cy, "✨'%.*s'", STRFMT_ARG(resolved_name));
    cy_topic_t* topic = NULL;
    ON_ASYNC_ERROR_IF(cy, NULL, topic_new(cy, &topic, resolved_name, hash, evictions, lage));
    return topic;
}

// =====================================================================================================================
//                                                  GOSSIP & SCOUT
// =====================================================================================================================

// The bottom-level gossip transmission function using unicast/multicast/broadcast transport.
// The priority is taken from the lane if available, otherwise nominal.
// The caller can provide writer and/or lane; the gossip will be sent over all provided resources;
// if none given, does nothing and returns success.
static cy_err_t send_gossip_raw(const cy_t* const          cy,
                                const cy_us_t              now,
                                const uint64_t             hash,
                                const uint32_t             evictions,
                                const int_fast8_t          lage,
                                const cy_str_t             name,
                                cy_subject_writer_t* const writer,
                                const cy_lane_t* const     lane)
{
    if ((writer == NULL) && (lane == NULL)) {
        return CY_OK; // Early exit to avoid unnecessary serialization.
    }
    // Serialize the header.
    byte_t buf[HEADER_BYTES] = { header_gossip, 0, 0, (byte_t)lage };
    (void)serialize_u64(&buf[8], hash);
    (void)serialize_u32(&buf[16], evictions);
    buf[HEADER_BYTES - 1] = (byte_t)name.len;
    // Compose the final message. No need to copy the name, the platform will have to do that anyway.
    const cy_bytes_t name_bytes = { .size = name.len, .data = name.str };
    const cy_bytes_t message    = { .size = HEADER_BYTES, .data = buf, .next = &name_bytes };
    // Send the message.
    const cy_prio_t                   priority = (lane == NULL) ? cy_prio_nominal : lane->prio;
    const cy_us_t                     dead     = now + MEGA;
    const cy_platform_vtable_t* const vt       = cy->platform->vtable;
    cy_err_t                          err      = CY_OK;
    if (writer != NULL) {
        err = vt->subject_writer_send(cy->platform, writer, dead, priority, message);
    }
    if ((lane != NULL) && (err == CY_OK)) {
        err = vt->unicast(cy->platform, lane, dead, message);
    }
    return err;
}

static cy_err_t send_gossip_multicast(const cy_topic_t* const topic, const cy_us_t now, cy_subject_writer_t* const wrt)
{
    return send_gossip_raw(topic->cy, //
                           now,
                           topic->hash,
                           topic->evictions,
                           topic_lage(topic, now),
                           cy_topic_name(topic),
                           wrt,
                           NULL);
}

static cy_err_t send_gossip_unicast(const cy_topic_t* const topic, const cy_us_t now, const cy_lane_t lane)
{
    return send_gossip_raw(topic->cy, //
                           now,
                           topic->hash,
                           topic->evictions,
                           topic_lage(topic, now),
                           cy_topic_name(topic),
                           NULL,
                           &lane);
}

static void unschedule_gossip(cy_topic_t* const topic) { olga_cancel(&topic->cy->olga, &topic->gossip_event); }

static void gossip_event_periodic(olga_t* const olga, olga_event_t* const event, const int64_t now)
{
    (void)olga;
    cy_topic_t* const topic = (cy_topic_t*)event->user;
    cy_t* const       cy    = topic->cy;
    topic_sync_subject_reader(topic);            // use this opportunity to repair the subscription if broken
    schedule_gossip_periodic(topic, now, false); // reschedule even if failed -- anther node might pick up
    // optional extension (may not be modeled): prefer broadcast initially.
    const bool broadcast = (topic->gossip_counter < cy->gossip_broadcast_ratio) || //
                           ((topic->gossip_counter % cy->gossip_broadcast_ratio) == 0);
    topic->gossip_counter++;
    cy_subject_writer_t* const writer = broadcast ? cy->broad_writer : topic->gossip_writer->handle;
    ON_ASYNC_ERROR_IF(cy, topic, send_gossip_multicast(topic, now, writer));
}

static void gossip_event_urgent(olga_t* const olga, olga_event_t* const event, const int64_t now)
{
    (void)olga;
    cy_topic_t* const topic = (cy_topic_t*)event->user;
    schedule_gossip_periodic(topic, now, false);
    CY_ASSERT(topic->cy->gossip_broadcast_ratio > 0);
    topic->gossip_counter = 0;
    ON_ASYNC_ERROR_IF(topic->cy, topic, send_gossip_multicast(topic, now, topic->cy->broad_writer));
}

static void schedule_gossip_periodic(cy_topic_t* const topic, const cy_us_t now, const bool suppressed)
{
    const cy_t* const cy = topic->cy;
    if (!is_implicit(topic)) {
        const cy_us_t dither    = cy->gossip_period / GOSSIP_PERIOD_DITHER_RATIO;
        cy_us_t       delay_min = 0;
        cy_us_t       delay_max = 0;
        if (suppressed) { // increase interval because another node is the dedicated gossiper for this topic
            delay_min = cy->gossip_period + dither;
            delay_max = cy->gossip_period * 3;
        } else {
            delay_min = cy->gossip_period - dither;
            delay_max = cy->gossip_period + dither;
            // optional extension (may not be modeled): temporarily increase rate after creation or repair events;
            // this also helps decluster events after simultaneous startup.
            if (topic->gossip_counter < cy->gossip_broadcast_ratio) {
                delay_min /= 16U;
            }
        }
        olga_defer(&topic->cy->olga,
                   now + random_int(topic->cy, delay_min, delay_max),
                   topic,
                   gossip_event_periodic,
                   &topic->gossip_event);
    } else {
        unschedule_gossip(topic);
    }
}

// To slightly simplify the implementation, we broadcast all urgent gossips.
// There is only one case when an urgent gossip is not required to be broadcast, see the model.
static void schedule_gossip_urgent(cy_topic_t* const topic, const cy_us_t now)
{
    const cy_t* const cy    = topic->cy;
    const bool        first = !olga_is_pending(&cy->olga, &topic->gossip_event);
    const cy_us_t     at    = now + random_int(topic->cy, 0, cy->gossip_urgent_delay_max);
    if ((at < topic->gossip_event.deadline) || first) {
        olga_defer(&topic->cy->olga, at, topic, gossip_event_urgent, &topic->gossip_event);
    } else {
        topic->gossip_event.handler = gossip_event_urgent;
    }
}

// The bottom-level scout transmission function. Scouts are always broadcast.
static cy_err_t do_send_scout(const cy_t* const cy, const cy_us_t now, const cy_str_t pattern)
{
    CY_ASSERT(pattern.len <= CY_TOPIC_NAME_MAX);
    byte_t buf[HEADER_BYTES + CY_TOPIC_NAME_MAX];
    buf[0] = header_scout;
    memset(&buf[1], 0, HEADER_BYTES - 2);
    buf[HEADER_BYTES - 1U] = (byte_t)pattern.len;
    memcpy(&buf[HEADER_BYTES], pattern.str, pattern.len);
    const cy_bytes_t message = { .size = HEADER_BYTES + pattern.len, .data = buf };
    const cy_us_t    dead    = now + MEGA;
    return cy->platform->vtable->subject_writer_send(cy->platform, cy->broad_writer, dead, cy_prio_nominal, message);
}

typedef enum
{
    gossip_broadcast,
    gossip_sharded,
    gossip_unicast,
    gossip_inline,
} gossip_scope_t;

// Process incoming gossip message related to a known local topic (same hash). Check for subject-ID divergences.
// The return value indicates whether we won arbitration against the gossip if there was a conflict (false if not).
static void on_gossip_known_topic(cy_t* const          cy,
                                  const cy_us_t        ts,
                                  cy_topic_t* const    mine,
                                  const uint32_t       evictions,
                                  const int8_t         lage,
                                  const gossip_scope_t scope)
{
    implicit_animate(mine);
    const int_fast8_t mine_lage = topic_lage(mine, ts);
    if (mine->evictions != evictions) {
        const bool win = (mine_lage > lage) || ((mine_lage == lage) && (mine->evictions > evictions));
        topic_merge_lage(mine, ts, lage); // merge lage AFTER the CRDT causality check
        CY_TRACE(cy,
                 "🔀 Divergence on '%.*s':\n"
                 "\t local  %s T%016jx@S%08jx evict=%ju lage=%+jd\n"
                 "\t remote %s T%016jx@S%08jx evict=%ju lage=%+jd",
                 STRFMT_ARG(cy_topic_name(mine)),
                 win ? "✅" : "❌",
                 (uintmax_t)mine->hash,
                 (uintmax_t)topic_subject_id(mine),
                 (uintmax_t)mine->evictions,
                 (intmax_t)mine_lage,
                 win ? "❌" : "✅",
                 (uintmax_t)mine->hash,
                 (uintmax_t)topic_subject_id_impl(mine->hash, evictions, cy->platform->subject_id_modulus),
                 (uintmax_t)evictions,
                 (intmax_t)lage);
        if (win) {
            // Critically, if we win, we ignore possible allocation collisions. Even if the remote sits on a subject-ID
            // that is currently used by another topic that we have, which could even lose arbitration, we ignore it
            // because the remote will have to move to catch up with us anyway, thus resolving the collision.
            // See https://github.com/OpenCyphal-Garage/cy/issues/28 and AcceptGossip() in Core.tla.
            // Per the model, we should gossip on the shard instead of broadcast, because subject-ID occupancy is not
            // changed, but it is also valid to use a simplification and always broadcast.
            schedule_gossip_urgent(mine, ts);
        } else {
            topic_allocate(mine, evictions, ts);
            CY_ASSERT(mine->gossip_event.handler == gossip_event_urgent);
            if (mine->evictions == evictions) { // no need to urgent-gossip: subject occupancy has not been altered
                schedule_gossip_periodic(mine, ts, true); // cancel urgent
            }
        }
    } else {
        topic_merge_lage(mine, ts, lage);
        // Suppress gossip (incl. urgent) if we cannot contribute newer states to the consensus process.
        // Inline and unicast gossips are only seen by a small subsets of nodes so they do not suppress others.
        // See the model for the rationale.
        const bool suppress = ((scope == gossip_broadcast) || (scope == gossip_sharded)) && //
                              (topic_lage(mine, ts) == lage) &&                             //
                              ((mine->gossip_event.handler == gossip_event_periodic) || (scope == gossip_broadcast));
        if (suppress) {
            schedule_gossip_periodic(mine, ts, true);
        }
        topic_sync_subject_reader(mine); // use this opportunity to repair the subscription if broken
    }
}

// We received a gossip message for a topic that is unknown to us. Check for subject-ID collisions.
// The return value indicates whether we won arbitration against the gossip if there was a conflict (false if not).
static void on_gossip_unknown_topic(cy_t* const    cy,
                                    const cy_us_t  ts,
                                    const uint64_t hash,
                                    const uint32_t evictions,
                                    const int8_t   lage)
{
    const uint32_t    subject_id = topic_subject_id_impl(hash, evictions, cy->platform->subject_id_modulus);
    cy_topic_t* const mine       = topic_find_by_subject_id(cy, subject_id);
    if (mine == NULL) {
        return; // We are not using this subject-ID, no collision.
    }
    CY_ASSERT(topic_subject_id(mine) == subject_id);
    const bool win = left_wins(mine, ts, lage, hash);
    CY_TRACE(cy,
             "💥 Collision on S%08jx:\n"
             "\t local  %s T%016jx@S%08jx evict=%ju lage=%+jd '%.*s'\n"
             "\t remote %s T%016jx@S%08jx evict=%ju lage=%+jd",
             (uintmax_t)topic_subject_id(mine),
             win ? "✅" : "❌",
             (uintmax_t)mine->hash,
             (uintmax_t)topic_subject_id(mine),
             (uintmax_t)mine->evictions,
             (intmax_t)topic_lage(mine, ts),
             STRFMT_ARG(cy_topic_name(mine)),
             win ? "❌" : "✅",
             (uintmax_t)hash,
             (uintmax_t)subject_id,
             (uintmax_t)evictions,
             (intmax_t)lage);
    // We don't need to do anything if we won except announcing to the infringing node that we are using this
    // subject-ID and that it has to move.
    // If we lost, we need to gossip this topic ASAP as well because every other participant on this topic
    // will also move, but the trick is that the others could have settled on different subject-IDs.
    // Everyone needs to publish their own new allocation and then we will pick max eviction counter of all.
    // Such gossips should be slightly delayed for optimal convergence performance; see the analytical models.
    if (win) {
        schedule_gossip_urgent(mine, ts);
    } else {
        topic_allocate(mine, mine->evictions + 1U, ts);
    }
}

static void on_gossip(cy_t* const          cy,
                      const cy_us_t        ts,
                      const uint64_t       hash,
                      const uint32_t       evictions,
                      const int_fast8_t    lage,
                      const cy_str_t       name,
                      const gossip_scope_t scope)
{
    cy_topic_t* mine = cy_topic_find_by_hash(cy, hash);
    if ((mine == NULL) && (name.len > 0) && ((scope == gossip_broadcast) || (scope == gossip_unicast))) {
        mine = topic_subscribe_if_matching(cy, name, hash, evictions, lage);
    }
    if (mine != NULL) {
        on_gossip_known_topic(cy, ts, mine, evictions, lage, scope);
    } else {
        on_gossip_unknown_topic(cy, ts, hash, evictions, lage);
    }
    diag_gossip_processed(cy, mine, name, hash);
}

typedef struct
{
    cy_us_t   now;
    cy_lane_t lane;
} scout_response_context_t;

static void* wkv_cb_topic_scout_response(const wkv_event_t evt)
{
    cy_topic_t* const topic = (cy_topic_t*)evt.node->value;
    // A destroyed verbatim subscriber is reaped after the next platform spin; a stray reply until then is harmless.
    if (!is_implicit(topic)) {
        cy_t* const                     cy  = topic->cy;
        const scout_response_context_t* ctx = (const scout_response_context_t*)evt.context;
        CY_TRACE(cy, "📢 %s", topic_repr(topic).str);
        ON_ASYNC_ERROR_IF(cy, topic, send_gossip_unicast(topic, ctx->now, ctx->lane));
    }
    return NULL;
}

// A scout message asks us to gossip matching explicit topics.
// We are at liberty to choose whether to broadcast the matching gossips or to unicast them directly to the
// asking node; either way the node will receive it. This flexibility allows resource-constrained nodes to handle
// this the easier way. If we only have a few topics, we don't even need to do anything here since by virtue of
// having few topics their gossip rate will be high, so the remote will hear about them soon enough.
// Thus, scout handling is essentially only useful in many-topic nodes, and in general-purpose implementations.
static void on_scout(cy_t* const cy, const cy_us_t ts, const cy_str_t name, const cy_lane_t lane)
{
    CY_TRACE(cy, "📢 '%.*s'", STRFMT_ARG(name));
    scout_response_context_t ctx = { .now = ts, .lane = lane };
    (void)wkv_match(&cy->topics_by_name, name, &ctx, wkv_cb_topic_scout_response);
}

// =====================================================================================================================
//                                                      PUBLISHER
// =====================================================================================================================

struct cy_publisher_t
{
    cy_topic_t* topic; // Many-to-one relationship, never NULL; the topic is reference counted.
    cy_prio_t   priority;
    cy_us_t     ack_timeout;     // Zero for default.
    cy_us_t     ack_timeout_max; // Zero for default.
};

cy_publisher_t* cy_advertise(cy_t* const cy, const cy_str_t name) { return cy_advertise_client(cy, name, 0); }

cy_publisher_t* cy_advertise_client(cy_t* const cy, const cy_str_t name, const size_t response_extent)
{
    if (cy == NULL) {
        return NULL;
    }
    char                name_buf[CY_TOPIC_NAME_MAX];
    const cy_resolved_t resolved = cy_resolve(cy, name, sizeof(name_buf), name_buf);
    if ((resolved.name.len > CY_TOPIC_NAME_MAX) || !resolved.verbatim) {
        return NULL; // publishers require verbatim names only
    }
    cy_publisher_t* const pub = mem_alloc_zero(cy, sizeof(*pub));
    if (pub == NULL) {
        return NULL;
    }
    const cy_err_t res = topic_ensure(cy, &pub->topic, resolved);
    pub->priority      = cy_prio_nominal;
    if (res == CY_OK) {
        CY_ASSERT(pub->topic != NULL);
        pub->topic->pub_count++;
        topic_sync_implicit(pub->topic);
        CY_ASSERT(!is_implicit(pub->topic));
        unicast_grow_extent(cy, response_extent + HEADER_BYTES);
    } else {
        mem_free(cy, pub);
    }
    CY_TRACE(cy,
             "✨ %s topic_count=%zu unicast_extent=%zu res=%jd",
             (res == CY_OK) ? topic_repr(pub->topic).str : "(failed)",
             cavl_count(cy->topics_by_hash),
             cy->unicast_extent,
             (intmax_t)res);
    return (res == CY_OK) ? pub : NULL;
}

// The distance to the oldest message that may still be retransmitted. The search starts from the initial tag because
// the tags may wrap around.
static byte_t compute_log_backlog(const cy_topic_t* const topic, const uint64_t tag)
{
    cy_tree_t* const root   = topic->pub_futures_by_tag;
    const cy_tree_t* oldest = cavl2_lower_bound(root, &topic->pub_tag_baseline, future_cavl_compare);
    oldest                  = (oldest != NULL) ? oldest : cavl2_min(root);
    const uint64_t distance = (oldest != NULL) ? (tag - ((const cy_future_t*)oldest)->key) : 0U;
    return (byte_t)min_i64(max_i64(log2_floor(distance) - 6, 0) / 2, 7);
}

// If lane is provided, unicast delivery will be used, otherwise normal multicast on the topic's subject.
static cy_err_t do_publish_impl(cy_publisher_t* const  pub,
                                const cy_us_t          deadline,
                                const cy_bytes_t       message,
                                const header_type_t    header_type,
                                const uint64_t         tag,
                                const cy_lane_t* const lane)
{
    cy_topic_t* const                 topic = pub->topic;
    cy_t* const                       cy    = topic->cy;
    const cy_platform_vtable_t* const vt    = cy->platform->vtable;
    CY_ASSERT(topic->pub_count > 0);

    // If this is a retransmission, pub_seqno has already moved on.
    const uint64_t seqno = tag - topic->pub_tag_baseline;
    CY_ASSERT(seqno < topic->pub_seqno);
    const cy_us_t now                  = cy_now(cy);
    const byte_t  log_timeout          = us_to_log_timeout(topic->pub_deadline_max - now);
    const byte_t  log_backlog          = compute_log_backlog(topic, tag);
    byte_t        header[HEADER_BYTES] = { (byte_t)header_type,
                                           (byte_t)((byte_t)log2_floor(seqno + 1U) | (byte_t)(log_timeout << 6U)),
                                           (byte_t)((byte_t)(log_timeout >> 2U) | (byte_t)(log_backlog << 2U)),
                                           (byte_t)topic_lage(topic, now) };
    (void)serialize_u32(&header[4], topic->evictions);
    (void)serialize_u64(&header[8], topic->hash);
    (void)serialize_u64(&header[16], tag);
    const cy_bytes_t headed_message = { .size = sizeof(header), .data = header, .next = &message };

    // Unicast writes do not require a subject writer, so we skip creating one.
    if (lane != NULL) {
        return vt->unicast(cy->platform, lane, deadline, headed_message);
    }

    // Lazy creation is the simplest option because a subject move may drop the writer, and reacquisition may fail,
    // so we'd have to retry anyway.
    // The subject writer is a very lightweight entity that is super cheap to construct (constant complexity expected)
    // so this is not expected to be a problem.
    const cy_err_t err = topic_sync_subject_writer(topic);
    if (err != CY_OK) {
        return err;
    }
    CY_ASSERT(topic->pub_writer != NULL);
    CY_ASSERT(topic_subject_id(topic) == topic->pub_writer->handle->subject_id);
    return vt->subject_writer_send(cy->platform, topic->pub_writer->handle, deadline, pub->priority, headed_message);
}

static cy_err_t do_publish(cy_publisher_t* const pub,
                           const cy_us_t         deadline,
                           const cy_bytes_t      message,
                           const header_type_t   header_type,
                           uint64_t* const       out_tag)
{
    if ((pub == NULL) || (deadline < 0) || ((message.data == NULL) && (message.size > 0))) {
        return CY_ERR_ARGUMENT;
    }
    cy_topic_t* const topic = pub->topic;
    CY_ASSERT(topic->pub_count > 0);
    const uint64_t tag = topic->pub_tag_baseline + topic->pub_seqno++;
    if (out_tag != NULL) {
        *out_tag = tag;
    }
    return do_publish_impl(pub, deadline, message, header_type, tag, NULL);
}

cy_err_t cy_publish(cy_publisher_t* const pub, const cy_us_t deadline, const cy_bytes_t message)
{
    return do_publish(pub, deadline, message, header_msg_be, NULL);
}

typedef struct
{
    cy_future_t     base; // The key is the tag.
    cy_publisher_t* owner;
    cy_us_t         deadline;

    bool     done;
    bool     acknowledged;
    bool     compromised; // Association reachability data invalid, do not update slack.
    cy_err_t error;       // Stores most recently seen error. New errors overwrite old ones.

    // Retransmission states.
    const cy_bytes_t* data;
    cy_us_t           ack_timeout;
    cy_us_t           ack_timeout_max;

    // The association set is captured at publication and it becomes the target set we require acks from.
    // If we started out with an empty set, it means that there are no known subscribers, so we will attempt to
    // discover some. We do this by waiting for a single ack from anyone and calling it a day. If more acks arrive
    // later, they will be processed for the topic and the assoc set updated accordingly in the background.
    size_t         assoc_capacity;
    size_t         assoc_remaining; // We could use bitmap_popcount() instead but we prefer lower complexity.
    bitmap_t*      assoc_knockout;
    association_t* assoc_set[]; // Ordered by remote-ID, allows bisection.
} publish_future_t;

static bool     publish_future_done(const cy_future_t* const base) { return ((const publish_future_t*)base)->done; }
static cy_err_t publish_future_error(const cy_future_t* const base) { return ((const publish_future_t*)base)->error; }

// When we're done with the future, we need to update the shared states of our associations.
static void publish_future_release_associations(publish_future_t* const self)
{
    cy_topic_t* const topic = self->owner->topic;
    for (size_t i = 0; i < self->assoc_capacity; i++) {
        association_t* const ass = self->assoc_set[i];
        self->assoc_set[i]       = NULL; // No longer safe to keep because we will decrement the pending refcount.

        // If this remote hasn't acknowledged the message, register ACK loss. Ignore lost acks if a newer tag was seen
        // as newer tags are stronger predictors of the future ability of the remote to acknowledge messages.
        // Don't register ack loss when canceled prematurely because there may not have been enough time for round trip.
        // Also, don't register any ack loss if at least one publication has failed, that is obvious.
        const uint64_t seqno = self->base.key - topic->pub_tag_baseline;
        CY_ASSERT(seqno < (1ULL << 48U)); // sanity/math check -- values above 2**48 are unreachable in practice.
        if (bitmap_test(self->assoc_knockout, i) && (seqno >= ass->seqno_witness) && (!self->compromised)) {
            ass->slack++;
        }

        // Decrement refcount and remove the association if the slack is too large.
        // If refcount is not zero, it is someone else's responsibility to remove it (unless revived by then).
        CY_ASSERT(ass->pending_count > 0);
        ass->pending_count--;
        if ((ass->slack >= topic->assoc_slack_limit) && (ass->pending_count == 0)) {
            association_forget(topic, ass);
        }
    }
    // Seal the state to make this idempotent.
    self->assoc_capacity = 0;
    mem_free(topic->cy, self->assoc_knockout);
    self->assoc_knockout = NULL;
}

// Invalidates the future -- the user callback may destroy it. Expect finalization & further access invalid.
static void publish_future_materialize(publish_future_t* const self, const cy_err_t error)
{
    CY_ASSERT(!self->done);
    self->done           = true;
    const cy_t* const cy = self->owner->topic->cy;
    self->error          = error;
    future_deadline_disarm(&self->base);
    future_index_remove(&self->base, &self->owner->topic->pub_futures_by_tag);
    publish_future_release_associations(self);
    bytes_undup(cy, self->data);
    self->data = NULL;
    future_notify(&self->base); // Invalidates the future. Expect finalization call.
}

static cy_us_t ack_timeout_next(const cy_us_t current, const cy_us_t max) { return sooner(current * 2, max); }

// Decides whether there enough room for the next full backoff window.
//
// The final attempt has a larger window, which is exactly what we want because if the RTT is larger than
// expected we may still be receiving the acks from the earlier attempts.
//
// For example, assume we have the initial timeout 1, the initial transmission time 10, total deadline 24.
// The transmissions will take place as follows:
//
//  - t=10: initial attempt     timeout=1   deadline=11     --> (11+1*2)<24
//  - t=11: 1st retry           timeout=2   deadline=13     --> (13+2*2)<24
//  - t=13: 2nd retry           timeout=4   deadline=17     --> (17+4*2)>24, last attempt
//  - passively wait for acks until 24, no further attempts.
static bool ack_is_last_attempt(const cy_us_t current_ack_deadline,
                                const cy_us_t current_ack_timeout,
                                const cy_us_t ack_timeout_max,
                                const cy_us_t total_deadline)
{
    const cy_us_t next_ack_timeout = ack_timeout_next(current_ack_timeout, ack_timeout_max);
    const cy_us_t remaining_budget = total_deadline - current_ack_deadline;
    return remaining_budget < next_ack_timeout;
}

// If we are supposed to try more attempts but we are already near the deadline, it means that there is a strong
// scheduler lag that prevented us from completing some of the attempts fully, and we can no longer rely on
// reachability information. We may still transmit but with only a short ACK timeout.
// If there is no lag, there is enough time left for the entire next timeout, see above; we tolerate the loss of a part
// of it.
static bool ack_is_late(const cy_us_t now,
                        const cy_us_t current_ack_timeout,
                        const cy_us_t ack_timeout_max,
                        const cy_us_t total_deadline)
{
    return (total_deadline - now) <= (ack_timeout_next(current_ack_timeout, ack_timeout_max) / 2);
}

static void publish_future_timeout(cy_future_t* const base, const cy_us_t scheduled, const cy_us_t now)
{
    CY_ASSERT(scheduled <= now); // scheduler invariant
    (void)scheduled;
    publish_future_t* const self  = (publish_future_t*)base;
    cy_topic_t* const       topic = self->owner->topic;
    cy_t* const             cy    = topic->cy;

    const bool sched_lag_error =
      (self->data != NULL) && ack_is_late(now, self->ack_timeout, self->ack_timeout_max, self->deadline);
    self->compromised = self->compromised || sched_lag_error;
    self->error       = sched_lag_error ? CY_ERR_LAG : self->error; // Weak error, may be overwritten below.

    // Beyond the maximum lag, every retry would be mistaken for our restart and delivered again, while we would ignore
    // the acks; see on_message_ack(). Stop well before that because newer messages may overtake the retry.
    const uint64_t lag     = topic->pub_seqno - (self->base.key - topic->pub_tag_baseline);
    const bool     too_old = lag > (SESSION_COUNTER_MAX_BACKWARD_LAG / 2U);

    // Check completion.
    CY_ASSERT(!self->done);
    if ((self->data == NULL) || (now >= self->deadline) || too_old) { // This is the final poll.
        publish_future_materialize(self, self->acknowledged ? CY_OK : CY_ERR_DELIVERY);
        return;
    }

    // Compute next deadline and decide if it's going to be the last attempt based on the remaining time.
    CY_ASSERT(now < self->deadline);
    self->ack_timeout          = ack_timeout_next(self->ack_timeout, self->ack_timeout_max); // exponential backoff
    const cy_us_t ack_deadline = sooner(self->ack_timeout + now, self->deadline); // manage possible scheduler lag
    const bool    last_attempt =
      ack_is_last_attempt(ack_deadline, self->ack_timeout, self->ack_timeout_max, self->deadline);
    const cy_us_t tx_deadline = last_attempt ? self->deadline : ack_deadline;
    CY_ASSERT(ack_deadline > now);

    // We can use multicast throughout, but it may be inefficient if we only need to reach few remaining subscribers.
    // This is not a correctness issue because each subscriber will receive our message at most once per attempt,
    // but rather an issue of efficiency: ideally we don't want to burden subscribers that already confirmed
    // the message with processing it again and then sending acks again. The first (maybe also ~2nd)
    // attempt always must be multicast because there may be new subscribers that we don't know about yet;
    // subsequent attempts MAY be unicast per heuristics that are subject to review/improvement.
    //
    // Potential improvement to consider: the unicast context is updated on received acks only; if stale,
    // it may cause repeated unicast delivery failures; we could possibly consider this in the heuristic?
    // We already have the last_seen in the association, we could also use that.
    const bool       unicast = (self->assoc_remaining == 1); // heuristic subject to review
    cy_lane_t        lane    = { 0 };                        // cppcheck-suppress unreadVariable
    const cy_lane_t* lane_p  = NULL;
    if (unicast) {
        const size_t assoc_idx = bitmap_clz(self->assoc_knockout, self->assoc_capacity);
        CY_ASSERT(assoc_idx < self->assoc_capacity);
        CY_ASSERT(bitmap_test(self->assoc_knockout, assoc_idx));
        const association_t* const assoc = self->assoc_set[assoc_idx];
        CY_ASSERT(assoc != NULL);
        lane = (cy_lane_t){ .id = assoc->remote_id, .ctx = assoc->unicast_ctx, .prio = self->owner->priority };
        CY_TRACE(cy,
                 "☝️ %s Unicast to N%016jx tag=%016jx",
                 topic_repr(topic).str,
                 (uintmax_t)assoc->remote_id,
                 (uintmax_t)self->base.key);
        lane_p = &lane;
    }

    // Send the message.
    const cy_err_t er = do_publish_impl(self->owner, tx_deadline, *self->data, header_msg_rel, self->base.key, lane_p);
    ON_ASYNC_ERROR_IF(cy, topic, er);
    self->compromised = self->compromised || (er != CY_OK);
    self->error       = (er != CY_OK) ? er : self->error; // May overwrite lag error because this one is stronger.

    // Schedule the next poll event.
    // If there is going to be another attempt, schedule the next timeout to fire when it's time to transmit;
    // otherwise, if this is the last attempt, we will only need to get back to this state at the final deadline.
    // If there will be no more attempts, we don't need to keep the payload, so we should free it early.
    if (last_attempt) {
        bytes_undup(cy, self->data); // Release memory ASAP, no longer going to need it.
        self->data = NULL;
    }
    future_deadline_arm(base, tx_deadline);

    // Notify if any errors occurred, even if not yet done. The user will check the done state.
    if ((er != CY_OK) || sched_lag_error) {
        CY_ASSERT(self->error != CY_OK);
        future_notify(&self->base); // Invalidates the future. Expect disposal.
    }
}

static void publish_future_dispose(cy_future_t* const base)
{
    publish_future_t* const self = (publish_future_t*)base;
    if (!self->done) {
        self->compromised = true; // Prevent slack adjustment because we're disposing early.
        publish_future_materialize(self, CY_OK);
    }
    CY_ASSERT(self->done);
    CY_ASSERT(self->assoc_capacity == 0);
    CY_ASSERT(self->assoc_knockout == NULL);
    CY_ASSERT(self->data == NULL);
    CY_ASSERT(!future_deadline_armed(base));
    CY_ASSERT(!future_indexed(base, self->owner->topic->pub_futures_by_tag));
    mem_free(base->cy, self);
}

static const cy_future_vtable_t publish_future_vtable = { .done    = publish_future_done,
                                                          .error   = publish_future_error,
                                                          .timeout = publish_future_timeout,
                                                          .dispose = publish_future_dispose };

static void publish_future_on_ack(publish_future_t* const self, const uint64_t remote_id, const bool positive)
{
    CY_ASSERT(!self->done);
    // Regardless of whether it's a positive ack or a nack, we need to cease further deliveries.
    const size_t idx   = association_bisect(self->assoc_set, self->assoc_capacity, remote_id);
    const bool   known = (idx < self->assoc_capacity) && (self->assoc_set[idx]->remote_id == remote_id);
    if (known && bitmap_test(self->assoc_knockout, idx)) {
        CY_ASSERT(self->assoc_set[idx]->pending_count > 0);
        bitmap_clear(self->assoc_knockout, idx);
        CY_ASSERT(self->assoc_remaining > 0);
        self->assoc_remaining--;
    }
    self->acknowledged = self->acknowledged || positive;      // optimistic success based on a single +ack
    if ((self->assoc_remaining == 0) && self->acknowledged) { // also handles the case of no known assoc at publication
        publish_future_materialize(self, CY_OK);
    }
}

cy_future_t* cy_publish_reliable(cy_publisher_t* const pub, const cy_us_t deadline, const cy_bytes_t message)
{
    if ((pub == NULL) || (deadline < 0) || ((message.data == NULL) && (message.size > 0))) {
        return NULL;
    }
    cy_topic_t* const topic = pub->topic;
    cy_t* const       cy    = topic->cy;

    // Prepare the future.
    publish_future_t* const fut =
      future_new(cy, &publish_future_vtable, sizeof(publish_future_t) + (topic->assoc_count * sizeof(association_t*)));
    if (fut == NULL) {
        return NULL;
    }
    fut->owner           = pub;
    fut->deadline        = deadline;
    fut->ack_timeout     = cy_ack_timeout(pub);
    fut->ack_timeout_max = cy_ack_timeout_max(pub);
    fut->assoc_capacity  = topic->assoc_count;
    fut->assoc_knockout  = bitmap_new(cy, fut->assoc_capacity);
    if ((fut->assoc_knockout == NULL) && (fut->assoc_capacity > 0)) {
        mem_free(cy, fut);
        return NULL;
    }

    // Compute the timings but don't arm the timer yet because transmission may still fail.
    // The transmission deadline of each attempt equals the next attempt time such that we don't enqueue duplicates.
    // The last attempt can take all of the remaining time.
    // If the application gave us a deadline that's too tight, that's on them -- we will still try hoping for the best.
    // Remember that the given deadline is a strict limit that we are not allowed to exceed.
    const cy_us_t now          = cy_now(cy);
    const cy_us_t ack_deadline = sooner(deadline, now + fut->ack_timeout);
    const bool    one_shot     = ack_is_last_attempt(ack_deadline, fut->ack_timeout, fut->ack_timeout_max, deadline);
    const cy_us_t tx_deadline  = one_shot ? deadline : ack_deadline;

    // If we anticipate retransmissions, copy the data. This is wasteful. There is a way to improve it though:
    // we can extend the transport API such that we could copy once into the TX queue memory and then hold it via
    // refcounting until we're done transmitting. See the old experimental libudpard implementation where we used
    // to have reliable delivery in the transport layer; we can borrow some ideas from there to minimize TX copy.
    if (!one_shot) {
        fut->data = bytes_dup(cy, message);
        if (fut->data == NULL) {
            mem_free(cy, fut->assoc_knockout);
            mem_free(cy, fut);
            return NULL;
        }
    } else {
        fut->data = NULL; // Not enough time for retransmissions, no need to copy the data.
    }

    topic->pub_deadline_max = later(topic->pub_deadline_max, deadline);

    // Once the fallible operations are completed, it is safe to transmit.
    // The initial transmission always uses multicast. We can switch to unicast later if only few nodes need retries.
    const cy_err_t res = do_publish(pub, tx_deadline, message, header_msg_rel, &fut->base.key);
    if (res != CY_OK) {
        bytes_undup(cy, fut->data); // No-op if NULL.
        mem_free(cy, fut->assoc_knockout);
        mem_free(cy, fut);
        return NULL;
    }

    // Populate the association pointer array ORDERED from low to high IDs for fast lookups.
    association_t* ass_cursor = (association_t*)cavl2_min(topic->assoc_by_remote_id);
    while ((fut->assoc_remaining < fut->assoc_capacity) && (ass_cursor != NULL)) {
        CY_ASSERT(fut->assoc_knockout != NULL);
        // Some associations may be pending removal already, skip them. There will be unused pointers but we don't care.
        if (ass_cursor->slack < topic->assoc_slack_limit) {
            bitmap_set(fut->assoc_knockout, fut->assoc_remaining);
            fut->assoc_set[fut->assoc_remaining] = ass_cursor;
            fut->assoc_remaining++;
            ass_cursor->pending_count++;
        } else {
            CY_ASSERT(ass_cursor->pending_count > 0); // Sanity check -- otherwise would have been removed.
        }
        ass_cursor = (association_t*)cavl2_next_greater((cy_tree_t*)ass_cursor);
    }
    fut->assoc_capacity = fut->assoc_remaining; // trim the tail; unused pointers are cheap to ignore.

    // Complete the final infallible steps.
    const bool insert_ok = future_index_insert(&fut->base, &topic->pub_futures_by_tag, fut->base.key);
    CY_ASSERT(insert_ok); // cannot fail by design
    (void)insert_ok;
    future_deadline_arm(&fut->base, tx_deadline);
    return &fut->base;
}

// How many most recently received seqnos to keep in the bitmap; older responses are ignored, see DESIGN.md.
// A lost response can be recovered until a response that is newer by this many is received. The server must not make
// assumptions about this value.
#define REQUEST_FUTURE_HISTORY 1536

// An instance is stored per remote node that replied to a request using reliable delivery.
// We use it to keep track of which responses have been seen and acknowledged in case our ack gets lost
// and the remote retransmits it again -- we need to make sure we don't eject duplicate responses to the app.
typedef struct
{
    cy_tree_t index_by_remote_id;
    uint64_t  remote_id;
    uint64_t  seqno_top;
    bitmap_t  seqno_acked[BITMAP_WORDS(REQUEST_FUTURE_HISTORY)]; // bit 0 = seqno_top, bit 1 = seqno_top-1, ...
} request_future_remote_t;
static_assert((sizeof(void*) > 4) || (sizeof(request_future_remote_t) <= (256 - 8)), "o1heap block spill");

typedef struct
{
    cy_t*    cy;
    uint64_t remote_id;
} request_future_remote_factory_context_t;

// Answers retransmitted reliable responses after the application has destroyed the request future.
// It holds only the fields the ack decision consults, so the future is handed over at disposal and freed.
// Per-remote states are never removed while the future lives, assuming futures are short-lived and/or the
// responder set is mostly constant; after handoff the record is query-only and can no longer grow. States:
//   solo         -- remote solo_remote_id acked seqno 0; the common single-responder shape, no tree, no second alloc
//   !solo, tree  -- promoted: per-remote bitmaps, answers NACK to everything that is not there
//   !solo, NULL  -- nothing acked, answers NACK to everything
typedef struct
{
    cy_tree_t        index;  // Keyed by tag. MUST be the first field for ptr equivalence.
    cy_list_member_t expiry; // Ordered by dead_at; head is newest. Enlisted only at handoff.
    uint64_t         tag;
    cy_us_t          dead_at;
    union
    {
        uint64_t   solo_remote_id; // iff solo
        cy_tree_t* tree;           // iff !solo; NULL means NONE
    } u;
    bool solo;
} request_ack_t;
static_assert((sizeof(void*) > 4) || (sizeof(request_ack_t) <= (64 - 8)), "o1heap block spill");

typedef struct
{
    cy_future_t base; // The key is the tag.
    cy_topic_t* topic;
    cy_us_t     liveness_timeout; // Inter-response timeout for stream liveness monitoring.

    cy_future_t* publish;
    cy_err_t     error; // Most recently seen error.

    uint64_t      response_count; // Unique responses after deduplication from all remotes combined.
    cy_response_t last_response;  // Overwritten when new responses arrive.

    // Deduplication state for remotes responding with reliable delivery; created on the first such response.
    // Handed over to the topic at disposal so it can keep answering retransmits after the future is gone.
    // NULL until the first reliable response arrives.
    request_ack_t* ack;
} request_future_t;

static int32_t request_future_remote_cavl_compare(const void* const user, const cy_tree_t* const node)
{
    const uint64_t outer = *(const uint64_t*)user;
    const uint64_t inner = ((const request_future_remote_t*)node)->remote_id;
    return (outer == inner) ? 0 : ((outer > inner) ? +1 : -1);
}

static cy_tree_t* request_future_remote_cavl_factory(void* const user)
{
    const request_future_remote_factory_context_t* const ctx = (const request_future_remote_factory_context_t*)user;
    request_future_remote_t* const node = mem_alloc_zero(ctx->cy, sizeof(request_future_remote_t)); //
    if (node != NULL) {
        node->remote_id = ctx->remote_id;
    }
    return (cy_tree_t*)node;
}

static int32_t request_ack_cavl_compare(const void* const user, const cy_tree_t* const node)
{
    const uint64_t outer = *(const uint64_t*)user;
    const uint64_t inner = ((const request_ack_t*)node)->tag;
    return (outer == inner) ? 0 : ((outer > inner) ? +1 : -1);
}

static request_ack_t* request_ack_new(const cy_t* const cy, const uint64_t tag)
{
    request_ack_t* const self = (request_ack_t*)mem_alloc_zero(cy, sizeof(request_ack_t));
    if (self != NULL) {
        self->index   = TREE_NULL;
        self->expiry  = LIST_MEMBER_NULL;
        self->tag     = tag;
        self->dead_at = BIG_BANG; // No deadline while the future owns it; request_ack_retain() sets the real one.
        self->u.tree  = NULL;     // Names the active union member; do not infer it from the zeroed storage.
        self->solo    = false;
    }
    return self;
}

// Serves detached (future-owned), swept, and torn-down records alike.
static void request_ack_destroy(cy_topic_t* const owner, request_ack_t* const self)
{
    const cy_t* const cy = owner->cy;
    CY_ASSERT(is_listed(&owner->request_acks_by_expiry, &self->expiry) ==
              cavl2_is_inserted(owner->request_acks_by_tag, &self->index));
    delist(&owner->request_acks_by_expiry, &self->expiry);
    cavl2_remove_if(&owner->request_acks_by_tag, &self->index);
    if (!self->solo) {
        while (self->u.tree != NULL) {
            request_future_remote_t* const remote = (request_future_remote_t*)self->u.tree;
            cavl2_remove(&self->u.tree, self->u.tree);
            mem_free(cy, remote);
        }
    }
    mem_free(cy, self);
}

static void request_ack_drop_stale(cy_topic_t* const owner, const cy_us_t now)
{
    while (true) {
        request_ack_t* const ack = LIST_TAIL(owner->request_acks_by_expiry, request_ack_t, expiry);
        if ((ack == NULL) || (ack->dead_at >= now)) {
            break;
        }
        CY_TRACE(owner->cy, "🧹 T%016jx tag=%016jx", (uintmax_t)owner->hash, (uintmax_t)ack->tag);
        request_ack_destroy(owner, ack);
    }
}

static bool request_ack_test(const request_ack_t* const self, const uint64_t remote_id, const uint64_t seqno)
{
    if (self == NULL) {
        return false;
    }
    if (self->solo) {
        return (self->u.solo_remote_id == remote_id) && (seqno == 0);
    }
    const request_future_remote_t* const remote =
      (request_future_remote_t*)cavl2_find(self->u.tree, &remote_id, request_future_remote_cavl_compare);
    return (remote != NULL) && (seqno <= remote->seqno_top) &&
           bitmap_test_bounded(remote->seqno_acked, REQUEST_FUTURE_HISTORY, remote->seqno_top - seqno);
}

// Returns true if the response should be acknowledged, false if we should stay silent.
// Sets out_fresh iff the response is genuinely new and must reach the app.
// The solo slot encodes exactly "R acked seqno 0", so it can only be claimed while the record is still empty.
static bool request_ack_admit(request_ack_t* const self,
                              cy_topic_t* const    topic,
                              const uint64_t       remote_id,
                              const uint64_t       seqno,
                              bool* const          out_fresh)
{
    cy_t* const cy = topic->cy;
    *out_fresh     = false;
    if (self->solo) {
        if ((self->u.solo_remote_id == remote_id) && (seqno == 0)) {
            return true; // Duplicate of the inlined ack; no promotion needed.
        }
        cy_tree_t*                              promoted = NULL;
        request_future_remote_factory_context_t solo_ctx = { .cy = cy, .remote_id = self->u.solo_remote_id };
        request_future_remote_t* const          node =
          (request_future_remote_t*)cavl2_find_or_insert(&promoted,
                                                         &solo_ctx.remote_id,
                                                         request_future_remote_cavl_compare,
                                                         &solo_ctx,
                                                         request_future_remote_cavl_factory);
        if (node == NULL) {
            ON_ASYNC_ERROR(cy, topic, CY_ERR_MEMORY);
            return false; // Still solo, nothing lost.
        }
        // A zero-allocated node means "known, nothing acked", so the inlined ack must be re-stated explicitly.
        bitmap_set(node->seqno_acked, 0); // seqno_top is already zero, and the inlined ack was for seqno 0.
        self->solo   = false;
        self->u.tree = promoted;
    } else if ((self->u.tree == NULL) && (seqno == 0)) {
        self->solo             = true;
        self->u.solo_remote_id = remote_id;
        *out_fresh             = true;
        return true;
    }
    // Generic per-remote path: find or create the remote state, then update its seqno frontier bitmap.
    request_future_remote_factory_context_t factory_ctx = { .cy = cy, .remote_id = remote_id };
    request_future_remote_t* const          remote      = (request_future_remote_t*)cavl2_find_or_insert(
      &self->u.tree, &remote_id, request_future_remote_cavl_compare, &factory_ctx, request_future_remote_cavl_factory);
    if (remote == NULL) {
        ON_ASYNC_ERROR(cy, topic, CY_ERR_MEMORY);
        return false;
    }
    if (seqno > remote->seqno_top) { // Pushes the frontier, need to shift the bitmap.
        bitmap_shift(remote->seqno_acked, REQUEST_FUTURE_HISTORY, seqno - remote->seqno_top);
        bitmap_set(remote->seqno_acked, 0); // 0th bit is always set, redundant but simple
        remote->seqno_top = seqno;
    } else { // earlier seqno below the frontier, which might be new if delivered out of order
        const uint64_t dist = remote->seqno_top - seqno;
        if (dist >= REQUEST_FUTURE_HISTORY) {
            // Too old, we don't know if it was accepted. An ACK could confirm a lost response; a NACK could end a live
            // stream because it means that we are no longer listening. Silence only costs a few useless retries.
            return false;
        }
        if (bitmap_test(remote->seqno_acked, (size_t)dist)) {
            return true; // duplicate, probably lost ack
        }
        bitmap_set(remote->seqno_acked, (size_t)dist); // genuinely new response just arrived out of order
    }
    CY_ASSERT(remote->seqno_top >= seqno);
    *out_fresh = true;
    return true;
}

// Hand over to the topic to answer retransmits after the future is gone. Allocation-free: dispose must be infallible.
static void request_ack_retain(cy_topic_t* const owner, request_ack_t* const self, const cy_us_t now)
{
    self->dead_at              = now + (CY_CONFIG_REQUEST_ACK_RETENTION_us);
    const cy_tree_t* const ins = cavl2_find_or_insert(
      &owner->request_acks_by_tag, &self->tag, request_ack_cavl_compare, self, cavl2_trivial_factory);
    CY_ASSERT(ins == &self->index); // Tags are unique per topic.
    (void)ins;
    enlist_head(&owner->request_acks_by_expiry, &self->expiry);
}

static void request_publish_callback(cy_future_t* const fut)
{
    request_future_t* const self = (request_future_t*)cy_future_context(fut).ptr[0];
    CY_ASSERT(self->publish == fut);
    // A response proves that the request is delivered, so the errors are no longer relevant.
    const cy_err_t err = (self->response_count == 0) ? cy_future_error(fut) : CY_OK;
    if (cy_future_done(fut)) { // In case there are intermediate updates. May be uncoverable.
        cy_future_destroy(fut);
        self->publish = NULL;
        if (err != CY_OK) {
            future_deadline_disarm(&self->base); // Unlikely to succeed, fail early.
        }
    }
    if (err != CY_OK) {
        self->error = err;
        future_notify(&self->base); // Invalidates self; expect disposal.
    }
}

// Returns true if the response is accepted, now or earlier; otherwise, it should not be replied to: we may be unable to
// accept it, but we are still listening, so a NACK would be wrong.
// Invalidates the future because it may be destroyed.
static bool request_on_response(request_future_t* const self,
                                const uint64_t          seqno,
                                const cy_message_ts_t   message,
                                const bool              reliable,
                                const cy_lane_t         lane)
{
    CY_ASSERT(seqno <= SEQNO40_MASK);
    CY_ASSERT(message.timestamp >= 0);
    CY_ASSERT(message.content != NULL);
    cy_t* const cy = self->base.cy;

    // The transport deduplicates messages, meaning that at this level only reliable responses require deduplication,
    // because the remote would retransmit if our acks are lost. We need to shield the application from that.
    if (reliable) {
        if (self->ack == NULL) {
            self->ack = request_ack_new(cy, self->base.key);
            if (self->ack == NULL) {
                ON_ASYNC_ERROR(cy, self->topic, CY_ERR_MEMORY);
                return false;
            }
        }
        bool       fresh       = false;
        const bool acknowledge = request_ack_admit(self->ack, self->topic, lane.id, seqno, &fresh);
        if (!fresh) {
            return acknowledge; // Duplicate, too old, or transient failure; the application must not see it.
        }
        CY_ASSERT(acknowledge); // A fresh response is always acked; the fall-through relies on it.
    }

    // At this point, the response is known to be unique. Rewrite the last stored response.
    self->response_count++;
    cy_message_refcount_dec(self->last_response.message.content); // NULL-safe
    self->last_response.remote_id = lane.id;
    self->last_response.seqno     = seqno;
    self->last_response.message   = message;
    cy_message_refcount_inc(self->last_response.message.content);

    // Refresh the liveness monitor: alert the application if responses cease to arrive regularly.
    // The message timestamp is not used because it is that of the first frame, which may be old.
    future_deadline_arm(&self->base, cy_now(cy) + self->liveness_timeout);

    // Notify the application that a new response is available.
    self->error = CY_OK;
    future_notify(&self->base); // Invalidates self; expect disposal.
    return true;
}

static bool request_future_done(const cy_future_t* const base)
{
    const request_future_t* const self = (const request_future_t*)base;
    return (self->last_response.message.content != NULL) || !future_deadline_armed(base); // got response or timed out
}
static cy_err_t request_future_error(const cy_future_t* const base) { return ((const request_future_t*)base)->error; }

static void request_future_timeout(cy_future_t* const base, const cy_us_t scheduled, const cy_us_t now)
{
    (void)scheduled;
    (void)now;
    request_future_t* const self = (request_future_t*)base;
    CY_ASSERT(!future_deadline_armed(base));
    self->error = CY_ERR_LIVENESS;
    future_notify(base); // Expect disposal.
}

static void request_future_dispose(cy_future_t* const base)
{
    request_future_t* const self  = (request_future_t*)base;
    cy_t* const             cy    = base->cy;
    cy_topic_t* const       topic = self->topic;
    if (self->publish != NULL) {
        cy_future_destroy(self->publish);
        self->publish = NULL;
    }
    future_deadline_disarm(base);
    const cy_us_t now = cy_now(cy); // sampled before deindexing to avoid vtable access during teardown
    future_index_remove(base, &topic->request_futures_by_tag);
    // A message destructor re-entering the RX path here would find no record yet; no sane transport does that.
    cy_message_refcount_dec(self->last_response.message.content); // NULL-safe
    // The acks that we sent for reliable responses may have been lost, in which case the remote would retransmit.
    // In that case we will need to respond the same way we did the first time without involving the application.
    // A record that acked nothing can only ever answer NACK, so it is freed rather than retained.
    if (self->ack != NULL) {
        if (self->ack->solo || (self->ack->u.tree != NULL)) {
            request_ack_retain(topic, self->ack, now);
        } else {
            request_ack_destroy(topic, self->ack);
        }
    }
    mem_free(cy, self);
}

static const cy_future_vtable_t request_future_vtable = { .done    = request_future_done,
                                                          .error   = request_future_error,
                                                          .timeout = request_future_timeout,
                                                          .dispose = request_future_dispose };

cy_future_t* cy_request(cy_publisher_t* const pub,
                        const cy_us_t         delivery_deadline,
                        const cy_us_t         response_timeout,
                        const cy_bytes_t      message)
{
    if ((pub == NULL) || (delivery_deadline < 0) || (response_timeout < 0) ||
        ((message.data == NULL) && (message.size > 0))) {
        return NULL;
    }
    cy_topic_t* const topic = pub->topic;
    cy_t* const       cy    = topic->cy;

    // Prepare the future.
    request_future_t* const fut = future_new(cy, &request_future_vtable, sizeof(request_future_t));
    if (fut == NULL) {
        return NULL;
    }
    fut->topic                           = topic;
    fut->liveness_timeout                = response_timeout;
    fut->last_response.message.timestamp = BIG_BANG;
    fut->last_response.message.content   = NULL;
    fut->ack                             = NULL;

    // Once fallible preparations are done, send the request.
    // Reliable publication is quite a can of worms but we use it as a black box here.
    fut->publish = cy_publish_reliable(pub, delivery_deadline, message);
    if (fut->publish == NULL) {
        mem_free(cy, fut);
        return NULL;
    }

    // Set up our future; this is infallible. Use the same tag for response correlation.
    const bool insert_ok = future_index_insert(&fut->base, &topic->request_futures_by_tag, fut->publish->key);
    CY_ASSERT(insert_ok); // cannot fail by design, tags are per-topic unique
    (void)insert_ok;
    future_deadline_arm(&fut->base, delivery_deadline + response_timeout); // Overflow is impractical, not checked.

    // Set up the publish future afterward because in theory it may trigger a callback immediately.
    cy_future_context_set(fut->publish, (cy_user_context_t){ { fut } });
    cy_future_callback_set(fut->publish, request_publish_callback);
    return &fut->base;
}

bool cy_is_request(const cy_future_t* const future)
{
    return (future != NULL) && (future->vtable == &request_future_vtable);
}

cy_response_t cy_response_borrow(const cy_future_t* const future)
{
    cy_response_t result = { 0 };
    if (cy_is_request(future)) {
        const request_future_t* const self = (const request_future_t*)future;
        result                             = self->last_response; // refcount not updated due to borrowing
    }
    return result;
}

cy_response_t cy_response_move(cy_future_t* const future)
{
    cy_response_t result = { 0 };
    if (cy_is_request(future)) {
        request_future_t* const self = (request_future_t*)future;
        result                       = self->last_response; // refcount not updated due to move
        // Erase the moved instance.
        self->last_response.remote_id         = UINT64_MAX; // arbitrary sentinel
        self->last_response.seqno             = UINT64_MAX; // ditto
        self->last_response.message.timestamp = BIG_BANG;
        self->last_response.message.content   = NULL;
    }
    return result;
}

uint64_t cy_response_count(const cy_future_t* const future)
{
    return cy_is_request(future) ? ((request_future_t*)future)->response_count : 0;
}

cy_prio_t cy_priority(const cy_publisher_t* const pub) { return (pub != NULL) ? pub->priority : cy_prio_nominal; }
void      cy_priority_set(cy_publisher_t* const pub, const cy_prio_t priority)
{
    if ((pub != NULL) && (((int)priority) >= 0) && (((int)priority) < CY_PRIO_COUNT)) {
        pub->priority = priority;
    }
}

static cy_us_t derive_ack_timeout(const cy_t* const cy, const cy_prio_t priority, const cy_us_t max)
{
    return sooner(cy->ack_baseline_timeout * (1LL << (byte_t)priority), max); // NOLINT(*signed*)
}

cy_us_t cy_ack_timeout(const cy_publisher_t* const pub)
{
    if (pub == NULL) {
        return BIG_BANG;
    }
    const cy_us_t max = cy_ack_timeout_max(pub);
    return (pub->ack_timeout > 0) ? sooner(pub->ack_timeout, max)
                                  : derive_ack_timeout(pub->topic->cy, pub->priority, max);
}

cy_us_t cy_ack_timeout_max(const cy_publisher_t* const pub)
{
    if (pub == NULL) {
        return BIG_BANG;
    }
    return (pub->ack_timeout_max > 0) ? pub->ack_timeout_max : pub->topic->cy->ack_timeout_max;
}

void cy_ack_timeout_set(cy_publisher_t* const pub, const cy_us_t timeout, const cy_us_t timeout_max)
{
    if (pub != NULL) {
        pub->ack_timeout     = later(timeout, 0);
        pub->ack_timeout_max = sooner(later(timeout_max, 0), SESSION_LIFETIME_us / 2);
    }
}

void cy_ack_timeout_default_set(cy_t* const cy, const cy_us_t baseline, const cy_us_t timeout_max)
{
    if (cy != NULL) {
        cy->ack_baseline_timeout =
          sooner((baseline > 0) ? baseline : ACK_BASELINE_DEFAULT_TIMEOUT_us, SESSION_LIFETIME_us / 2);
        cy->ack_timeout_max =
          sooner((timeout_max > 0) ? timeout_max : ACK_TIMEOUT_MAX_DEFAULT_us, SESSION_LIFETIME_us / 2);
    }
}

cy_topic_t* cy_publisher_topic(const cy_publisher_t* const pub) { return (pub != NULL) ? pub->topic : NULL; }

void cy_unadvertise(cy_publisher_t* const pub)
{
    if (pub == NULL) {
        return;
    }
    cy_topic_t* const topic = pub->topic;

    // Dereference the topic.
    CY_ASSERT(!is_implicit(topic));
    CY_ASSERT(topic->pub_count > 0);
    topic->pub_count--;
    CY_ASSERT(!is_implicit(pub->topic));
    topic_sync_implicit(topic); // topics are destroyed lazily via garbage collection to avoid state loss

    // Bye bye.
    mem_free(topic->cy, pub);
}

// =====================================================================================================================
//                                                      SUBSCRIBER
// =====================================================================================================================

typedef struct
{
    // The extent from the application without the overhead.
    size_t extent_pure;

    // The reordering mode ensures that the application sees a monotonically increasing sequence of message tags
    // per remote publisher.
    // If less than zero, no frame reordering will be used -- they will be ejected in the order of arrival.
    // Otherwise, out-of-order arrivals will be interned while waiting for the missing frames to show up
    // to fill the gaps. If the gaps are not filled within this time window, the interned frames will be
    // ejected in the order of their tags, and the missing frames even if arrive later will be dropped.
    cy_us_t reordering_window;

    // Future will materialize with CY_ERR_LIVENESS if no new messages were seen in this time.
    // It will continue to receive new messages despite the error, which will clear once new messages arrive.
    cy_us_t liveness_timeout;
} subscriber_params_t;

typedef struct subscriber_t
{
    cy_future_t base;
    bool        verbatim; // True if the name is not a pattern; i.e., matches only a single topic.

    subscriber_root_t*   root; // Many-to-one relationship, never NULL.
    struct subscriber_t* next; // Lists all subscribers under the same root.

    uint64_t     message_count;
    cy_arrival_t last_arrival;
    cy_us_t      last_active_at; // For liveness monitoring; the message timestamp may be much older.
    cy_err_t     error;          // Most recently seen error. Updated on every error.
    bool         disposed;

    subscriber_params_t params;

    cy_tree_t* index_reordering_by_remote_id;
    cy_list_t  list_reordering_by_recency;
} subscriber_t;

static bool subscriber_done(const cy_future_t* const base)
{
    const subscriber_t* const self = (const subscriber_t*)base;
    if (self->last_arrival.message.content != NULL) {
        return true;
    }
    return (self->params.liveness_timeout > 0) && !future_deadline_armed(base);
}
static cy_err_t subscriber_error(const cy_future_t* const base) { return ((const subscriber_t*)base)->error; }

static void subscriber_destroy(subscriber_t* const self);
static void subscriber_notify_error(subscriber_t* const self, const cy_err_t error);

static void subscriber_timeout(cy_future_t* const base, const cy_us_t scheduled, const cy_us_t now)
{
    (void)scheduled;
    (void)now;
    subscriber_t* const self = (subscriber_t*)base;
    CY_ASSERT((self->root != NULL) && (self->root->cy == base->cy));
    if (!self->disposed) {
        subscriber_notify_error(self, CY_ERR_LIVENESS);
    } else {
        subscriber_destroy(self); // self invalidated
    }
}

static void subscriber_dispose(cy_future_t* const base)
{
    subscriber_t* const self = (subscriber_t*)base;
    CY_ASSERT(!self->disposed); // use after free
#if CY_CONFIG_TRACE
    char name[CY_TOPIC_NAME_MAX + 1];
    cy_subscriber_name(base, name);
    CY_TRACE(base->cy, "🗑️ %s", name);
#endif
    future_deadline_arm(base, 0);
    self->disposed = true;
    // Release message early.
    cy_message_refcount_dec(self->last_arrival.message.content); // NULL-safe.
    self->last_arrival.message.content = NULL;
}

static const cy_future_vtable_t subscriber_vtable = { .done    = subscriber_done,
                                                      .error   = subscriber_error,
                                                      .timeout = subscriber_timeout,
                                                      .dispose = subscriber_dispose };

static cy_arrival_t make_arrival(const cy_topic_t* const topic,
                                 const cy_lane_t         lane,
                                 const uint64_t          message_tag,
                                 const cy_message_ts_t   message)
{
    const cy_breadcrumb_t bread = { .cy          = topic->cy,
                                    .priority    = lane.prio,
                                    .remote_id   = lane.id,
                                    .topic_hash  = topic->hash,
                                    .message_tag = message_tag,
                                    .seqno       = 0, // Starts a new sequence.
                                    .unicast_ctx = lane.ctx };
    return (cy_arrival_t){ .message = message, .breadcrumb = bread };
}

// Returns false if the message was dropped because the subscriber was already disposed when called; the caller must
// then not acknowledge it. Disposal from within the callback itself returns true: the application did see the message.
static bool subscriber_notify(subscriber_t* const self, const cy_arrival_t arrival)
{
    if (self->disposed) {
        return false;
    }
    cy_message_refcount_dec(self->last_arrival.message.content); // NULL-safe
    self->last_arrival = arrival;                                // overwrite last message -- queue message deep
    cy_message_refcount_inc(self->last_arrival.message.content);
    self->message_count++;
    self->last_active_at = cy_now(self->base.cy);
    if (self->params.liveness_timeout > 0) {
        future_deadline_arm(&self->base, self->last_active_at + self->params.liveness_timeout);
    }
    CY_ASSERT(self->base.vtable->done(&self->base));
    subscriber_notify_error(self, CY_OK);
    return true;
}

static void subscriber_notify_error(subscriber_t* const self, const cy_err_t error)
{
    self->error = error;
    future_notify(&self->base);
}

// --------------------------------------------------------------------------------------------------------------------
// RELIABLE MESSAGE DEDUPLICATION TO MITIGATE ACK LOSS

// Older messages are refused because we don't know if they are duplicates, see DESIGN.md.
// A lost message can be recovered until a reliable message that is newer by this many is received; best-effort messages
// on the same topic are counted as well.
// Shouldn't be too large because every update requires bit shifting throughout.
#define DEDUP_HISTORY 1536U

// An instance is kept per remote node that publishes messages on a given topic, or unicast.
// It is used for deduplication of reliable messages received from that remote; duplications occur when the remote
// doesn't receive (enough) acks and is trying to retransmit while we already have the message from prior attempts.
// Stale instances are removed on timeout.
typedef struct dedup_t
{
    cy_tree_t        index_remote_id; // For lookup when new reliable messages received.
    cy_list_member_t list_recency;    // For removal of old entries when a remote ceases publishing.

    uint64_t remote_id;
    cy_us_t  last_active_at;

    // bitmap[0]=tag, bitmap[1]=tag, bitmap[2]=tag, ..., bitmap[63]=tag-63
    // tag itself is always true so setting zeroth bit is redundant, but is simpler.
    uint64_t tag;
    bitmap_t bitmap[BITMAP_WORDS(DEDUP_HISTORY)];
} dedup_t;
static_assert((sizeof(void*) > 4) || (sizeof(dedup_t) <= (256 - 8)), "should fit in a small o1heap block");

typedef struct
{
    cy_topic_t* owner;
    uint64_t    remote_id;
    uint64_t    tag;
} dedup_factory_context_t;

// Returns true if duplicate. Does not alter the state.
static bool dedup_check(const dedup_t* const self, const uint64_t tag)
{
    const uint64_t rev = self->tag - tag; // Wrapping arithmetic.
    return (rev < DEDUP_HISTORY) && bitmap_test(self->bitmap, (size_t)rev);
}

// Enlist/refresh recency so an entry whose tag was not committed is still reaped by dedup_drop_stale, not leaked.
static void dedup_touch(dedup_t* const self, cy_topic_t* const owner, const cy_us_t now)
{
    self->last_active_at = now;
    enlist_head(&owner->sub_list_dedup_by_recency, &self->list_recency);
}

// True if we no longer know whether the message is a duplicate. Does not alter the state.
static bool dedup_too_old(const dedup_t* const self, const uint64_t tag)
{
    const uint64_t rev = self->tag - tag; // Wrapping arithmetic.
    return (rev >= DEDUP_HISTORY) && (rev <= SESSION_COUNTER_MAX_BACKWARD_LAG);
}

// Record a not-yet-seen tag that is not too old (caller checked). Deferred until acceptance, else a message nobody
// accepted would be mistaken for a duplicate and falsely acked on retransmit.
static void dedup_commit(dedup_t* const self, const uint64_t tag)
{
    CY_ASSERT(!dedup_too_old(self, tag));
    const uint64_t fwd = tag - self->tag; // Wrapping arithmetic.
    const uint64_t rev = self->tag - tag; // Wrapping arithmetic.
    if (rev < DEDUP_HISTORY) {            // Out-of-order but within the window.
        CY_ASSERT(!bitmap_test(self->bitmap, (size_t)rev));
        bitmap_set(self->bitmap, (size_t)rev);
    } else { // Push the frontier. A large jump or a session restart clears the bitmap.
        bitmap_shift(self->bitmap, DEDUP_HISTORY, fwd);
        self->tag = tag;
        bitmap_set(self->bitmap, 0);
    }
}

static void dedup_destroy(dedup_t* const self, cy_topic_t* const owner)
{
    delist(&owner->sub_list_dedup_by_recency, &self->list_recency);
    CY_ASSERT(cavl2_is_inserted(owner->sub_index_dedup_by_remote_id, &self->index_remote_id));
    cavl2_remove(&owner->sub_index_dedup_by_remote_id, &self->index_remote_id);
    mem_free(owner->cy, self);
}

static void dedup_drop_stale(cy_topic_t* const owner, const cy_us_t now)
{
    while (true) {
        dedup_t* const dd = LIST_TAIL(owner->sub_list_dedup_by_recency, dedup_t, list_recency);
        if ((dd == NULL) || ((dd->last_active_at + (CY_CONFIG_DEDUP_RETENTION_us)) >= now)) {
            break;
        }
        CY_TRACE(owner->cy, "🧹 N%016jx tag=%016jx", (uintmax_t)dd->remote_id, (uintmax_t)dd->tag);
        dedup_destroy(dd, owner);
    }
}

static int32_t dedup_cavl_compare(const void* const user, const cy_tree_t* const node)
{
    const uint64_t outer = *(const uint64_t*)user;
    const uint64_t inner = ((const dedup_t*)node)->remote_id;
    return (outer == inner) ? 0 : ((outer > inner) ? +1 : -1);
}

static cy_tree_t* dedup_factory(void* const user)
{
    const dedup_factory_context_t* const ctx   = (dedup_factory_context_t*)user;
    dedup_t* const                       state = mem_alloc_zero(ctx->owner->cy, sizeof(dedup_t));
    if (state != NULL) {
        state->remote_id = ctx->remote_id;
        state->tag       = ctx->tag; // Bitmap bit 0 is not set so it won't be rejected as duplicate.
    }
    CY_TRACE(ctx->owner->cy,
             "🧹 N%016jx tag=%016jx: %s",
             (uintmax_t)ctx->remote_id,
             (uintmax_t)ctx->tag,
             (state != NULL) ? "ok" : "OUT OF MEMORY");
    return (state != NULL) ? &state->index_remote_id : NULL;
}

// --------------------------------------------------------------------------------------------------------------------
// MESSAGE ORDERING RECOVERY TO MITIGATE TRANSPORT REORDERING AND RELIABLE RETRANSMISSIONS

// Maximum number of interned messages to keep. If more messages need to be stored, the ones with the lowest linearized
// tag will be forcibly evicted, advancing the frontier tag.
#define REORDERING_CAPACITY 16U

static void reordering_on_window_expiration(olga_t* const sched, olga_event_t* const event, const cy_us_t now);

typedef struct
{
    cy_tree_t       index_lin_tag;
    uint64_t        lin_tag; // UINT64_MAX if empty.
    cy_prio_t       priority;
    cy_message_ts_t message;
} reordering_slot_t;
static_assert((sizeof(void*) > 4) || (sizeof(reordering_slot_t) <= (64 - 8)), "should fit in a small o1heap block");

static int32_t reordering_slot_cavl_compare(const void* const user, const cy_tree_t* const node)
{
    const uint64_t outer = *(const uint64_t*)user;
    const uint64_t inner = ((const reordering_slot_t*)node)->lin_tag;
    return (outer == inner) ? 0 : ((outer > inner) ? +1 : -1);
}

// Subscribers operating in the ordered mode use this instance, one per (remote node & topic) per subscription,
// to enforce strictly-increasing order of message tags (modulo 2**64) from each remote node.
//
// Missing messages are waited for according to the reordering_window, then they are considered lost and the gap
// is closed by advancing the expected tag; if missing messages show up later, they are considered late and dropped.
// Each subscription must have its own instance because they may use different settings (e.g., reordering window).
//
// A slot may be ejected on timeout asynchronously with message arrival, which is why the reordering state has to
// store the full state associated with the message. A pattern subscription may receive messages from multiple topics
// matching the pattern; we need separate reordering state per topic per publisher, keeping in mind that the same
// remote may publish on multiple topics matching our subscriber.
//
// TODO: Consider a simpler design where instead of a tree, interned messages are stored in a fixed array of
//       8~16 elements, ordered by linearized tag with a fixed (tag-index) offset. New arrivals shift the array.
typedef struct
{
    cy_tree_t        index;        // For lookup when new messages received by (remote-ID, topic hash).
    cy_list_member_t list_recency; // For removal of old entries when a remote ceases publishing.
    olga_event_t     timeout;      // Expires on reordering window closure.

    uint64_t remote_id;
    cy_us_t  last_active_at;

    // Metadata needed for asynchronous ejection.
    // The topic will be kept alive by our subscription, so there is no lifetime issue. Same for the substitutions.
    subscriber_t*        subscriber;
    cy_topic_t*          topic;
    cy_unicast_context_t unicast_ctx; // Updated with the latest received message.

    uint64_t   tag_baseline;         // First seen tag in this state; subtract from incoming tags for linearization.
    uint64_t   last_ejected_lin_tag; // Linearized tag seen by the application; lesser tags are not allowed.
    size_t     interned_count;       // Number of currently allocated slots. Usually zero or one.
    cy_tree_t* interned_by_lin_tag;  // reordering_slot_t indexed by linearized tag.
} reordering_t;

typedef struct
{
    cy_lane_t     lane;
    subscriber_t* subscriber;
    cy_topic_t*   topic;
    uint64_t      tag;
} reordering_context_t;

// Remove the slot and invoke the user callback.
static void reordering_eject(reordering_t* const self, reordering_slot_t* const slot)
{
    CY_ASSERT(slot != NULL);
    CY_ASSERT(self->topic->cy == self->subscriber->root->cy);
    const cy_t* const cy = self->topic->cy;

    // Remove the slot from the index.
    CY_ASSERT(cavl2_is_inserted(self->interned_by_lin_tag, &slot->index_lin_tag));
    cavl2_remove(&self->interned_by_lin_tag, &slot->index_lin_tag);
    CY_ASSERT(self->interned_count > 0);
    self->interned_count--;
    CY_ASSERT((self->interned_by_lin_tag == NULL) == (self->interned_count == 0));

    // Update the state with the removed slot.
    CY_ASSERT(slot->lin_tag < (1ULL << 48U)); // ensure linearized by comparing against some unreachable value
    CY_ASSERT(self->subscriber->params.reordering_window >= 0); // we should only end up here if ordered mode is used
    CY_ASSERT(slot->lin_tag > self->last_ejected_lin_tag);      // ensure ordered sequence seen by the application
    self->last_ejected_lin_tag = slot->lin_tag;

    // Construct the arrival instance. It copies the relevant states from the slot so that it can be destroyed.
    CY_ASSERT(slot->message.timestamp >= 0);
    CY_ASSERT(slot->message.content != NULL);
    const cy_arrival_t arrival =
      make_arrival(self->topic,
                   (cy_lane_t){ .id = self->remote_id, .ctx = self->unicast_ctx, .prio = slot->priority },
                   slot->lin_tag + self->tag_baseline,
                   slot->message);
    mem_free(cy, slot); // Free the slot before the callback to give the application more memory to work with.

    // Store the message and notify the client.
    (void)subscriber_notify(self->subscriber, arrival);
    cy_message_refcount_dec(arrival.message.content);
}

static void reordering_scan(reordering_t* const self, bool force_first)
{
    while (true) {
        reordering_slot_t* const slot =
          CAVL2_TO_OWNER(cavl2_min(self->interned_by_lin_tag), reordering_slot_t, index_lin_tag);
        if (slot == NULL) {
            olga_cancel(&self->topic->cy->olga, &self->timeout);
            break;
        }
        if (force_first || ((self->last_ejected_lin_tag + 1U) == slot->lin_tag)) {
            force_first = false;
            reordering_eject(self, slot);
        } else { // We have pending slots but there is a gap, need to wait for missing messages to arrive first.
            const cy_us_t deadline = slot->message.timestamp + self->subscriber->params.reordering_window;
            olga_defer(&self->topic->cy->olga, deadline, self, reordering_on_window_expiration, &self->timeout);
            break;
        }
    }
}

static void reordering_on_window_expiration(olga_t* const sched, olga_event_t* const event, const cy_us_t now)
{
    (void)sched;
    (void)now;
    reordering_scan(event->user, true);
}

// Ejects all messages in the correct order and leaves the state empty & idle.
// Silent drop is to be used during teardown when we don't want to invoke the callback to avoid reentrancy issues.
static void reordering_eject_all(reordering_t* const self, const bool silenced)
{
    while (self->interned_count > 0) {
        reordering_slot_t* const slot =
          CAVL2_TO_OWNER(cavl2_min(self->interned_by_lin_tag), reordering_slot_t, index_lin_tag);
        CY_ASSERT((slot != NULL) && cavl2_is_inserted(self->interned_by_lin_tag, &slot->index_lin_tag));
        if (!silenced) {
            reordering_eject(self, slot);
        } else {
            cavl2_remove(&self->interned_by_lin_tag, &slot->index_lin_tag);
            self->interned_count--;
            cy_message_refcount_dec(slot->message.content);
            mem_free(self->topic->cy, slot);
        }
    }
    CY_ASSERT(self->interned_count == 0);
    CY_ASSERT(self->interned_by_lin_tag == NULL);
    olga_cancel(&self->topic->cy->olga, &self->timeout);
}

static void reordering_resequence(reordering_t* const self, const uint64_t tag)
{
    // We do NOT accept the message immediately because we don't know if it's in order or not, as we don't have state.
    // For example, if we receive tag 3, we don't know if it's in a sequence of (3 2 1) or (3 4 5); to properly
    // handle the former case without message loss we start with the reordering delay.
    CY_ASSERT(self->interned_count == 0);
    CY_ASSERT(self->interned_by_lin_tag == NULL);
    self->tag_baseline         = tag - (REORDERING_CAPACITY / 2U);
    self->last_ejected_lin_tag = 0;
}

// When a new message is received, let the reordering manager decide if it can be ejected or it needs to be interned.
// Returns true if the message is accepted (either ejected or interned) and should be acknowledged (because the
// application will eventually see it); false if this is a late drop and should not be acknowledged.
// This is only intended for use when the reordering window is non-negative, otherwise no reordering manager is needed.
static bool reordering_push(reordering_t* const   self,
                            const uint64_t        tag,
                            const cy_prio_t       priority,
                            const cy_message_ts_t message)
{
    CY_ASSERT(self->subscriber->params.reordering_window >= 0);
    CY_ASSERT(self->topic->cy == self->subscriber->root->cy);
    cy_t* const cy = self->topic->cy;

    // Dispatch the message according to its tag ordering.
    uint64_t     lin_tag  = tag - self->tag_baseline;
    const size_t capacity = REORDERING_CAPACITY;

    // Late drops must refresh recency too: while the remote keeps retransmitting a window-dropped tag, the state must
    // survive, or its reaping would let the retransmit be resequenced as a fresh session -- delivered out of order and
    // falsely acked.
    self->last_active_at = cy_now(cy);
    enlist_head(&self->subscriber->list_reordering_by_recency, &self->list_recency);

    // Late arrival or duplicate, the gap is already closed and the application has moved on, cannot accept.
    // Note that this check does not detect possible duplicates that are currently interned; this is checked below.
    if (lin_tag <= self->last_ejected_lin_tag) {
        CY_TRACE(cy,
                 "🔢 LATE/DUP: N%016jx tag=%016jx lin_tag=%016jx last_ejected_lin_tag=%016jx",
                 (uintmax_t)self->remote_id,
                 (uintmax_t)tag,
                 (uintmax_t)lin_tag,
                 (uintmax_t)self->last_ejected_lin_tag);
        return false;
    }

    if (lin_tag > INT64_MAX) {
        const uint64_t backward_distance = self->last_ejected_lin_tag - lin_tag; // Wrapping arithmetic.
        if (backward_distance <= SESSION_COUNTER_MAX_BACKWARD_LAG) {
            CY_TRACE(cy,
                     "🔢 LATE/BACKWARD: N%016jx tag=%016jx lin_tag=%016jx last_ejected_lin_tag=%016jx",
                     (uintmax_t)self->remote_id,
                     (uintmax_t)tag,
                     (uintmax_t)lin_tag,
                     (uintmax_t)self->last_ejected_lin_tag);
            return false;
        }
        CY_TRACE(cy,
                 "🔢 RESEQUENCING/BACKWARD: N%016jx tag=%016jx lin_tag=%016jx last_ejected_lin_tag=%016jx",
                 (uintmax_t)self->remote_id,
                 (uintmax_t)tag,
                 (uintmax_t)lin_tag,
                 (uintmax_t)self->last_ejected_lin_tag);
        reordering_eject_all(self, false);
        reordering_resequence(self, tag);
        lin_tag = tag - self->tag_baseline;
    }

    // If the message is too far ahead, either the remote has restarted or we are just holding too many old messages.
    // Either way we will need to move the window a little to the right, which we do now.
    // We move it only by the bare minimum amount to minimize losses to forced ejections.
    while ((self->interned_count > 0) && (lin_tag > (self->last_ejected_lin_tag + capacity))) {
        reordering_scan(self, true);
    }
    // Any callback that ran before this point (the stale sweep in on_message, the forced ejects above) may have
    // disposed this sub; the current message is not delivered yet, so refuse it rather than falsely ack it.
    // Disposal by the current message's own delivery happens below and stays acked (see subscriber_notify).
    if (self->subscriber->disposed) {
        return false;
    }

    const cy_lane_t lane = { .id = self->remote_id, .ctx = self->unicast_ctx, .prio = priority };

    // The next expected message can be ejected immediately. No need to allocate state, happy fast path, most common.
    if (lin_tag == self->last_ejected_lin_tag + 1U) {
        self->last_ejected_lin_tag = lin_tag;
        const bool delivered       = subscriber_notify(self->subscriber, make_arrival(self->topic, lane, tag, message));
        reordering_scan(self, false); // The just-ejected message may have closed an earlier gap.
        return delivered;
    }

    // If we are still too far ahead, the remote has probably restarted or the gap is too large to swallow.
    if (lin_tag > (self->last_ejected_lin_tag + capacity)) {
        CY_TRACE(cy,
                 "🔢 RESEQUENCING: N%016jx tag=%016jx lin_tag=%016jx last_ejected_lin_tag=%016jx",
                 (uintmax_t)self->remote_id,
                 (uintmax_t)tag,
                 (uintmax_t)lin_tag,
                 (uintmax_t)self->last_ejected_lin_tag);
        CY_ASSERT(self->interned_count == 0); // The above logic will have emptied the interned messages in this case.
        reordering_resequence(self, tag);
        lin_tag = tag - self->tag_baseline;
    }

    // The most difficult case -- the message is ahead of the next expected but within the reordering window,
    // we need to intern it and hope for the missing messages to arrive before the reordering window expiration.
    // It may still be a duplicate if somehow it made it past the topic-wise duplicate filter, so we check for that too.
    // For the assertion to hold, we must ensure that the reordering capacity is at least 4, otherwise the resequencing
    // logic would set the baseline too low for the assertion to hold.
    CY_ASSERT(lin_tag > (self->last_ejected_lin_tag + 1U));
    CY_ASSERT(lin_tag <= (self->last_ejected_lin_tag + capacity));
    reordering_slot_t* const slot = mem_alloc_zero(cy, sizeof(reordering_slot_t));
    if (slot == NULL) {
        CY_TRACE(cy,
                 "🔢 OUT OF MEMORY: N%016jx tag=%016jx lin_tag=%016jx last_ejected_lin_tag=%016jx",
                 (uintmax_t)self->remote_id,
                 (uintmax_t)tag,
                 (uintmax_t)lin_tag,
                 (uintmax_t)self->last_ejected_lin_tag);
        ON_ASYNC_ERROR(cy, self->topic, CY_ERR_MEMORY);
        subscriber_notify_error(self->subscriber, CY_ERR_MEMORY);
        return false;
    }
    const cy_tree_t* const slot_tree = cavl2_find_or_insert(
      &self->interned_by_lin_tag, &lin_tag, reordering_slot_cavl_compare, &slot->index_lin_tag, cavl2_trivial_factory);
    if (slot_tree != &slot->index_lin_tag) {
        // There is already an interned message with the same tag, drop the duplicate.
        CY_TRACE(cy,
                 "🔢 DUP: N%016jx tag=%016jx lin_tag=%016jx last_ejected_lin_tag=%016jx",
                 (uintmax_t)self->remote_id,
                 (uintmax_t)tag,
                 (uintmax_t)lin_tag,
                 (uintmax_t)self->last_ejected_lin_tag);
        mem_free(cy, slot);
        return true; // Duplicate accepted for reliability semantics; idempotent drop for the application.
    }
    cy_message_refcount_inc(message.content); // stayin' alive
    slot->lin_tag  = lin_tag;
    slot->priority = priority;
    slot->message  = message;
    self->interned_count++;
    CY_ASSERT((self->interned_count == 1) || olga_is_pending(&cy->olga, &self->timeout));
    // Re-arm against the current head-of-line slot. A newly inserted lower lin_tag may need a later deadline.
    reordering_slot_t* const first_slot =
      CAVL2_TO_OWNER(cavl2_min(self->interned_by_lin_tag), reordering_slot_t, index_lin_tag);
    CY_ASSERT(first_slot != NULL);
    const cy_us_t deadline = first_slot->message.timestamp + self->subscriber->params.reordering_window;
    olga_defer(&cy->olga, deadline, self, reordering_on_window_expiration, &self->timeout);
    return true; // Interned messages will eventually be ejected and seen by the application.
}

static void reordering_destroy(reordering_t* const self, const bool silenced)
{
    reordering_eject_all(self, silenced);
    delist(&self->subscriber->list_reordering_by_recency, &self->list_recency);
    CY_ASSERT(cavl2_is_inserted(self->subscriber->index_reordering_by_remote_id, &self->index));
    cavl2_remove(&self->subscriber->index_reordering_by_remote_id, &self->index);
    mem_free(self->subscriber->root->cy, self);
}

static void reordering_drop_stale(subscriber_t* const owner, const cy_us_t now)
{
    while (true) {
        reordering_t* const rr = LIST_TAIL(owner->list_reordering_by_recency, reordering_t, list_recency);
        if ((rr == NULL) || ((rr->last_active_at + SESSION_LIFETIME_us) >= now)) {
            break;
        }
        CY_TRACE(owner->root->cy, "🧹 N%016jx topic=%016jx", (uintmax_t)rr->remote_id, (uintmax_t)rr->topic->hash);
        reordering_destroy(rr, false);
    }
}

static int32_t reordering_cavl_compare(const void* const user, const cy_tree_t* const node)
{
    const reordering_context_t* const outer = (const reordering_context_t*)user;
    const reordering_t*               inner = (const reordering_t*)node;
    if (outer->lane.id == inner->remote_id) {
        return (outer->topic->hash == inner->topic->hash) ? 0 : ((outer->topic->hash > inner->topic->hash) ? +1 : -1);
    }
    return (outer->lane.id > inner->remote_id) ? +1 : -1;
}

static cy_tree_t* reordering_cavl_factory(void* const user)
{
    const reordering_context_t* const outer = (const reordering_context_t*)user;
    reordering_t* const               self  = mem_alloc_zero(outer->subscriber->root->cy, sizeof(reordering_t));
    if (self != NULL) {
        self->timeout             = OLGA_EVENT_INIT;
        self->remote_id           = outer->lane.id;
        self->subscriber          = outer->subscriber;
        self->topic               = outer->topic;
        self->interned_count      = 0;
        self->interned_by_lin_tag = NULL;
        reordering_resequence(self, outer->tag);
    }
    CY_TRACE(outer->topic->cy,
             "🔢 REORDERING: N%016jx tag=%016jx: %s",
             (uintmax_t)outer->lane.id,
             (uintmax_t)outer->tag,
             (self != NULL) ? "ok" : "OUT OF MEMORY");
    return (self != NULL) ? &self->index : NULL;
}

// --------------------------------------------------------------------------------------------------------------------
// SUBSCRIPTION DATA PATH

// Returns true if the message was accepted, false if it should not be acknowledged (e.g. late drop for ordered subs).
static bool on_message(cy_t* const           cy,
                       cy_topic_t* const     topic,
                       const uint64_t        tag,
                       const cy_message_ts_t message,
                       const bool            reliable,
                       const cy_lane_t       lane)
{
    implicit_animate(topic);
    const cy_us_t now = cy_now(cy); // The message timestamp may be much older because it is that of the first frame.

    // Reliable transfers may be duplicated in case of ACK loss.
    // Non-reliable transfers are deduplicated by the transport, which makes them much more efficient.
    // With no local subscribers we cannot accept, so we only passively consult the dedup filter (never mutate it) to
    // re-ack messages already accepted earlier in case our acks got lost.
    if (topic->couplings == NULL) { // Subscribers do not exist. Do not accept the message.
        if (reliable) {
            const dedup_t* const dedup =
              CAVL2_TO_OWNER(cavl2_find(topic->sub_index_dedup_by_remote_id, &lane.id, dedup_cavl_compare),
                             dedup_t, //
                             index_remote_id);
            return (dedup != NULL) && dedup_check(dedup, tag);
        }
        return false;
    }
    // Consult the dedup filter now; commit is deferred to the tail, after acceptance (see dedup_commit).
    dedup_t* dedup = NULL;
    if (reliable) {
        dedup_drop_stale(topic, now); // Sweep before insert; a factory must never mutate the target tree.
        dedup_factory_context_t ctx = { .owner = topic, .remote_id = lane.id, .tag = tag };
        dedup = CAVL2_TO_OWNER(cavl2_find_or_insert(&topic->sub_index_dedup_by_remote_id, // ------
                                                    &lane.id,
                                                    dedup_cavl_compare,
                                                    &ctx,
                                                    dedup_factory),
                               dedup_t,
                               index_remote_id);
        if (dedup == NULL) {
            ON_ASYNC_ERROR(cy, topic, CY_ERR_MEMORY);
            // We could notify subscribers about the error, but the value of that notification is rather low.
            // If we chose to do that, we would need to scan all couplings and subscribers.
            return false; // The remote will retransmit and we might be able to accept it then.
        }
        CY_ASSERT(dedup->remote_id == lane.id);
        dedup_touch(dedup, topic, now);
        if (dedup_check(dedup, tag)) {
            CY_TRACE(cy, "🍒 Dup N%016jx tag=%016jx", (uintmax_t)lane.id, (uintmax_t)tag);
            return true; // Already received, ack but don't process.
        }
        if (dedup_too_old(dedup, tag)) { // Losing a message without an ack is better than a silent duplicate.
            CY_TRACE(cy, "⌛ Old N%016jx tag=%016jx", (uintmax_t)lane.id, (uintmax_t)tag);
            return false; // Must not ack because it may have been lost.
        }
    }
    // Go over the matching subscribers and invoke the handlers.
    // Remember that one topic may match many subscribers, and a single pattern subscriber may match many topics.
    bool                       acknowledge = false;
    const cy_topic_coupling_t* cpl         = topic->couplings;
    while (cpl != NULL) {
        const cy_topic_coupling_t* const next_cpl = cpl->next;
        subscriber_t*                    sub      = cpl->root->head;
        CY_ASSERT(sub != NULL); // Otherwise it should have been removed from the coupling list.
        while (sub != NULL) {
            subscriber_t* const next_sub = sub->next;
            if (sub->disposed) { // Skip to avoid acknowledging the message erroneously.
                CY_TRACE(cy, "🦘 Skipping disposed subscriber %p", (void*)sub);
                sub = next_sub;
                continue;
            }
            const bool use_reordering = (sub->params.reordering_window >= 0); // minimums enforced at API level
            if (use_reordering) {
                reordering_drop_stale(sub, now); // Sweep before insert; factory must not mutate the tree.
                reordering_context_t ctx = {
                    .lane       = lane,
                    .subscriber = sub,
                    .topic      = topic, // The topic and coupling references will be kept alive by the subscriber.
                    .tag        = tag,
                };
                // Will either find an existing state or create a new one; NULL on OOM only.
                reordering_t* const rr = CAVL2_TO_OWNER(cavl2_find_or_insert(&sub->index_reordering_by_remote_id, //
                                                                             &ctx,
                                                                             reordering_cavl_compare,
                                                                             &ctx,
                                                                             reordering_cavl_factory),
                                                        reordering_t,
                                                        index);
                if (rr != NULL) { // Simply ignore on OOM, nothing we can do.
                    CY_ASSERT(rr->remote_id == lane.id);
                    CY_ASSERT(rr->topic == topic);
                    CY_ASSERT(rr->subscriber == sub);
                    rr->unicast_ctx = lane.ctx; // keep the latest known return path discovery from the transport
                    if (reordering_push(rr, tag, lane.prio, message)) {
                        // NOTE: If the subscriber is destroyed while there are messages interned in the reordering
                        // buffer, the remote might be mislead into thinking that the application has received the
                        // messages while this is not technically true. This is more of an API design issue -- ideally
                        // the application would need to actually consume all interned messages before disposing the
                        // future. But the reality is that RELIABLE delivery where acknowledgements are semantically
                        // significant to the application is rarely used with ORDERED subscribers.
                        acknowledge = true;
                    }
                } else {
                    ON_ASYNC_ERROR(cy, topic, CY_ERR_MEMORY);
                    subscriber_notify_error(sub, CY_ERR_MEMORY);
                }
            } else if (subscriber_notify(sub, make_arrival(topic, lane, tag, message))) {
                acknowledge = true;
            }
            sub = next_sub;
        }
        cpl = next_cpl;
    }
    // The entry cannot have been reaped since dedup_touch: the library is non-reentrant.
    if (reliable && acknowledge) {
        CY_ASSERT(dedup != NULL);
        CY_ASSERT(dedup->remote_id ==
                  lane.id); // Still the entry we touched; the subscriber loop cannot have reaped it.
        dedup_commit(dedup, tag);
    }
    return acknowledge;
}

// This is linear complexity but we expect to have few subscribers per topic, so it is acceptable.
// The returned value is at least large enough for the header.
static size_t subscription_extent_w_overhead(const cy_topic_t* const topic)
{
    size_t                     total = 0;
    const cy_topic_coupling_t* cpl   = topic->couplings;
    CY_ASSERT(cpl != NULL);
    while (cpl != NULL) {
        const subscriber_t* sub = cpl->root->head;
        CY_ASSERT(sub != NULL);
        while (sub != NULL) {
            total = larger(total, sub->params.extent_pure);
            sub   = sub->next;
        }
        cpl = cpl->next;
    }
    CY_TRACE(topic->cy, "📬 %s extent=%zu", topic_repr(topic).str, total);
    return total + HEADER_BYTES; // Overflow is impractical, not checked.
}

// Returns non-NULL on OOM, which aborts the traversal early.
// The topology is:
//      topic [1] --> [*] coupling [*] --> [1] subscriber_root [1] --> [*] subscriber
static void* wkv_cb_couple_new_subscription(const wkv_event_t evt)
{
    const subscriber_t* const sub   = (subscriber_t*)evt.context;
    cy_topic_t* const         topic = (cy_topic_t*)evt.node->value;
    cy_t* const               cy    = topic->cy;

    // Traverse the couplings of this topic, check if the topic is already coupled with the root of this subscriber.
    bool coupled = false;
    for (const cy_topic_coupling_t* cpl = topic->couplings; (cpl != NULL) && !coupled; cpl = cpl->next) {
        coupled = cpl->root == sub->root;
    }

    // Sample the old parameters before the new coupling is created to decide if we need to refresh the subject reader.
    const size_t   extent_old = (topic->sub_reader != NULL) ? topic->sub_reader->handle->extent : 0;
    const cy_err_t res = coupled ? CY_OK : topic_couple(topic, sub->root, evt.substitution_count, evt.substitutions);
    if (res == CY_OK) {
        if ((topic->sub_reader != NULL) && (subscription_extent_w_overhead(topic) > extent_old)) {
            CY_TRACE(cy, "🚧 %s subject reader refresh", topic_repr(topic).str);
            reader_grow_extent(cy, topic->sub_reader, subscription_extent_w_overhead(topic));
        }
        topic_sync_subject_reader(topic);
    }
    return (CY_OK == res) ? NULL : "";
}

// Either finds an existing subscriber root or creates a new one. NULL if OOM.
// A subscriber root corresponds to a unique subscription name (with possible wildcards), hosting at least 1 subscriber.
static cy_err_t ensure_subscriber_root(cy_t* const cy, const cy_resolved_t resolved, subscriber_root_t** const out_root)
{
    CY_ASSERT((cy != NULL) && (resolved.name.str != NULL) && (resolved.name.len > 0U) && (out_root != NULL));
    CY_ASSERT((resolved.pin == UINT16_MAX) || resolved.verbatim); // enforced during name resolution

    // Find or allocate a tree node. If exists, return as-is.
    wkv_node_t* const node = wkv_set(&cy->subscribers_by_name, resolved.name);
    if (node == NULL) {
        return CY_ERR_MEMORY;
    }
    if (node->value != NULL) {
        subscriber_root_t* const root = (subscriber_root_t*)node->value;
        *out_root                     = root;
        if (root->needs_scouting) {
            CY_ASSERT((resolved.pin == UINT16_MAX) &&
                      !resolved.verbatim); // can't pin patterns; can only scout patterns
            const cy_err_t err   = do_send_scout(cy, cy_now(cy), resolved.name);
            root->needs_scouting = err != CY_OK;
            ON_ASYNC_ERROR_IF(cy, NULL, err);
        }
        return CY_OK;
    }
    CY_TRACE(cy, "✨'%.*s'", STRFMT_ARG(resolved.name));

    // Otherwise, allocate a new root, if possible.
    node->value = mem_alloc_zero(cy, sizeof(subscriber_root_t));
    if (node->value == NULL) {
        wkv_del(&cy->subscribers_by_name, node);
        return CY_ERR_MEMORY;
    }
    subscriber_root_t* const root = (subscriber_root_t*)node->value;
    root->cy                      = cy;

    // Insert the new root into the indexes.
    root->index_name = node;
    if (!resolved.verbatim) {
        root->index_pattern = wkv_set(&cy->subscribers_by_pattern, resolved.name);
        if (root->index_pattern == NULL) {
            wkv_del(&cy->subscribers_by_name, node);
            mem_free(cy, root);
            return CY_ERR_MEMORY;
        }
        CY_ASSERT(root->index_pattern->value == NULL);
        root->index_pattern->value = root;
        const cy_err_t err         = do_send_scout(cy, cy_now(cy), resolved.name);
        root->needs_scouting       = err != CY_OK;
        ON_ASYNC_ERROR_IF(cy, NULL, err);
    } else {
        root->index_pattern  = NULL;
        root->needs_scouting = false;
        const cy_err_t res   = topic_ensure(cy, NULL, resolved);
        if (res != CY_OK) {
            wkv_del(&cy->subscribers_by_name, node);
            mem_free(cy, root);
            return res;
        }
    }

    *out_root = root;
    return CY_OK;
}

static subscriber_t* subscribe(cy_t* const cy, const cy_str_t name, const subscriber_params_t params)
{
    CY_ASSERT((cy != NULL) && (params.reordering_window >= -1));
    char                name_buf[CY_TOPIC_NAME_MAX + 1U];
    const cy_resolved_t resolved = cy_resolve(cy, name, sizeof(name_buf), name_buf);
    if (resolved.name.len > CY_TOPIC_NAME_MAX) {
        return NULL;
    }
    CY_ASSERT((resolved.pin == UINT16_MAX) || resolved.verbatim); // enforced during name resolution
    name_buf[resolved.name.len] = 0; // this is not needed for the logic but helps with tracing (if enabled)
    subscriber_t* const sub     = future_new(cy, &subscriber_vtable, sizeof(subscriber_t));
    if (sub == NULL) {
        return NULL;
    }
    sub->params                       = params;
    sub->last_arrival.message.content = NULL;
    sub->last_active_at               = cy_now(cy);
    const cy_err_t res                = ensure_subscriber_root(cy, resolved, &sub->root);
    if (res != CY_OK) {
        mem_free(cy, sub);
        return NULL;
    }
    CY_ASSERT(sub->root != NULL);
    sub->next       = sub->root->head;
    sub->root->head = sub;
    if (NULL != wkv_match(&cy->topics_by_name, resolved.name, sub, wkv_cb_couple_new_subscription)) {
        subscriber_destroy(sub);
        return NULL;
    }
    unicast_grow_extent(cy, params.extent_pure + HEADER_BYTES);
    sub->verbatim = resolved.verbatim; // Cache once, is useful.
    // liveness monitoring is disabled by default
    CY_TRACE(cy,
             "✨'%.*s' extent_pure=%zu rwin=%jd",
             STRFMT_ARG(resolved.name),
             params.extent_pure,
             (intmax_t)params.reordering_window);
    return sub;
}

cy_future_t* cy_subscribe(cy_t* const cy, const cy_str_t name, const size_t extent)
{
    if (cy != NULL) {
        const subscriber_params_t params = { .extent_pure = extent, .reordering_window = -1 };
        return (cy_future_t*)subscribe(cy, name, params);
    }
    return NULL;
}

cy_future_t* cy_subscribe_ordered(cy_t* const    cy,
                                  const cy_str_t name,
                                  const size_t   extent,
                                  const cy_us_t  reordering_window)
{
    if ((cy != NULL) && (reordering_window >= 0)) {
        const subscriber_params_t params = {
            .extent_pure       = extent,
            .reordering_window = sooner(reordering_window, SESSION_LIFETIME_us / 2), // sane limit for extra paranoia
        };
        return (cy_future_t*)subscribe(cy, name, params);
    }
    return NULL;
}

bool cy_is_subscriber(const cy_future_t* const future)
{
    return (future != NULL) && (future->vtable == &subscriber_vtable);
}

cy_arrival_t cy_arrival_borrow(const cy_future_t* const future)
{
    if (cy_is_subscriber(future)) {
        const subscriber_t* const self = (const subscriber_t*)future;
        if (self->last_arrival.message.content != NULL) {
            return self->last_arrival;
        }
    }
    return (cy_arrival_t){ 0 };
}

cy_arrival_t cy_arrival_move(cy_future_t* const future)
{
    if (cy_is_subscriber(future)) {
        subscriber_t* const self = (subscriber_t*)future;
        if (self->last_arrival.message.content != NULL) {
            const cy_arrival_t out             = self->last_arrival;
            self->last_arrival.message.content = NULL;
            return out;
        }
    }
    return (cy_arrival_t){ 0 };
}

uint64_t cy_arrival_count(const cy_future_t* const future)
{
    return cy_is_subscriber(future) ? ((const subscriber_t*)future)->message_count : 0;
}

cy_us_t cy_subscriber_timeout(const cy_future_t* const future)
{
    return cy_is_subscriber(future) ? ((const subscriber_t*)future)->params.liveness_timeout : 0;
}

void cy_subscriber_timeout_set(cy_future_t* const future, const cy_us_t timeout)
{
    if (cy_is_subscriber(future)) {
        subscriber_t* const self = (subscriber_t*)future;
        CY_ASSERT(!self->disposed); // use after free
        self->params.liveness_timeout = sooner(later(0, timeout), KILO * MEGA * MEGA);
        // Any argument resets the pending liveness error. It may re-appear later.
        if (self->error == CY_ERR_LIVENESS) {
            self->error = CY_OK;
        }
        // Apply the timeout immediately.
        if (self->params.liveness_timeout > 0) {
            future_deadline_arm(future, self->last_active_at + self->params.liveness_timeout);
        } else {
            future_deadline_disarm(future);
        }
    }
}

void cy_subscriber_name(const cy_future_t* const future, char* const out_name)
{
    if (out_name != NULL) {
        if (cy_is_subscriber(future)) {
            const subscriber_t* const self = (const subscriber_t*)future;
            wkv_get_key(&self->root->cy->subscribers_by_name, self->root->index_name, out_name);
        } else {
            *out_name = '\0';
        }
    }
}

cy_substitution_set_t cy_subscriber_substitutions(const cy_future_t* const future, const cy_topic_t* const topic)
{
    cy_substitution_set_t out = { .count = 0, .substitutions = NULL };
    if (cy_is_subscriber(future)) {
        const subscriber_t* const self = (const subscriber_t*)future;
        CY_ASSERT(!self->disposed); // use after free
        if (self->verbatim) {       // instant result for verbatim subscribers, no need to scan.
            static const cy_substitution_t sentinel;
            out.substitutions = &sentinel;
        } else if (topic != NULL) {
            const cy_topic_coupling_t* cpl = topic->couplings;
            while (cpl != NULL) {
                const subscriber_t* sub = cpl->root->head;
                CY_ASSERT(sub != NULL); // Otherwise it should have been removed from the coupling list.
                while (sub != NULL) {
                    if (sub == self) {
                        out.count         = cpl->substitution_count;
                        out.substitutions = cpl->substitutions;
                        CY_ASSERT(out.substitutions != NULL); // never NULL even if empty
                        return out;
                    }
                    sub = sub->next;
                }
                cpl = cpl->next;
            }
        } else {
            (void)0; // Bad call.
        }
    }
    return out;
}

static void topic_decouple_subscriber_root(cy_topic_t* const topic, const subscriber_root_t* const root)
{
    CY_ASSERT((topic != NULL) && (root != NULL));
    const cy_t* const     cy  = topic->cy;
    cy_topic_coupling_t** cpl = &topic->couplings;
    while (*cpl != NULL) {
        cy_topic_coupling_t* const this = *cpl;
        if (this->root == root) {
            *cpl = this->next;
            mem_free(cy, this);
        } else {
            cpl = &this->next;
        }
    }
    // Reordering states keep raw topic pointers, which are invalid once the topic is detached and later destroyed.
    // Remove all reordering states bound to this topic under this subscriber root.
    for (subscriber_t* sub = root->head; sub != NULL; sub = sub->next) {
        for (reordering_t* rr = CAVL2_TO_OWNER(cavl2_min(sub->index_reordering_by_remote_id), reordering_t, index);
             rr != NULL;) {
            reordering_t* const next = (reordering_t*)cavl2_next_greater((cy_tree_t*)rr);
            if (rr->topic == topic) {
                reordering_destroy(rr, true); // silenced to prevent callback invocation and related reentrancy issues
            }
            rr = next;
        }
    }
    topic_sync_subject_reader(topic);
    topic_sync_implicit(topic); // topics are destroyed lazily to avoid premature state loss
}

static void subscriber_destroy(subscriber_t* const self)
{
    cy_t* const              cy   = self->base.cy;
    subscriber_root_t* const root = self->root;
    CY_ASSERT((root != NULL) && (root->cy == cy));
    CY_ASSERT(self->base.callback == NULL); // Must have been reset beforehand by the future framework.
    future_deadline_disarm(&self->base);
#if CY_CONFIG_TRACE
    char name[CY_TOPIC_NAME_MAX + 1];
    cy_subscriber_name(&self->base, name);
    CY_TRACE(cy, "🗑️ %s", name);
#endif

    // Drop all pending ordered messages first because the states keep pointers into topic couplings.
    while (self->index_reordering_by_remote_id != NULL) {
        reordering_t* const rr = CAVL2_TO_OWNER(cavl2_min(self->index_reordering_by_remote_id), reordering_t, index);
        CY_ASSERT(rr != NULL);
        reordering_destroy(rr, true);
    }
    CY_ASSERT(self->list_reordering_by_recency.head == NULL);
    CY_ASSERT(self->list_reordering_by_recency.tail == NULL);

    // Delist this subscriber from the root.
    subscriber_t** sub = &root->head;
    while ((*sub != NULL) && (*sub != self)) {
        sub = &(*sub)->next;
    }
    CY_ASSERT(*sub == self);
    if (*sub == self) {
        *sub = self->next; // cppcheck-suppress nullPointerRedundantCheck
    }
    self->next = NULL;

    // If this was the last subscriber under the root, destroy all couplings and the root itself.
    if (root->head == NULL) {
        for (cy_topic_t* topic = cy_topic_iter_first(cy); topic != NULL;) {
            cy_topic_t* const next = cy_topic_iter_next(topic);
            topic_decouple_subscriber_root(topic, root); // may demote the topic to implicit for later destruction
            topic = next;
        }
        if (root->index_pattern != NULL) {
            wkv_del(&cy->subscribers_by_pattern, root->index_pattern);
            root->index_pattern = NULL;
        }
        if (root->index_name != NULL) {
            wkv_del(&cy->subscribers_by_name, root->index_name);
            root->index_name = NULL;
        }
        mem_free(cy, root);
    }

    // Finish it.
    cy_message_refcount_dec(self->last_arrival.message.content); // NULL-safe.
    mem_free(cy, self);
}

// Does not alter seqno; the caller is responsible for that.
static cy_err_t do_respond(cy_breadcrumb_t* const breadcrumb,
                           const cy_us_t          deadline,
                           const cy_bytes_t       message,
                           const header_type_t    type,
                           const byte_t           tag,
                           const byte_t           log_timeout)
{
    CY_ASSERT((breadcrumb != NULL) && (breadcrumb->cy != NULL) && (deadline >= 0));

    // Compose the header.
    CY_ASSERT(breadcrumb->seqno <= SEQNO40_MASK);
    byte_t header[HEADER_BYTES] = { (byte_t)type, tag };
    (void)serialize_u40(&header[2], breadcrumb->seqno);
    header[7] = log_timeout;
    (void)serialize_u64(&header[8], breadcrumb->topic_hash);
    (void)serialize_u64(&header[16], breadcrumb->message_tag);
    const cy_bytes_t headed_message = { .size = sizeof(header), .data = header, .next = &message };

    // Send the unicast response.
    const cy_lane_t lane = { .id   = breadcrumb->remote_id,
                             .ctx  = breadcrumb->unicast_ctx,
                             .prio = breadcrumb->priority };
    return breadcrumb->cy->platform->vtable->unicast(breadcrumb->cy->platform, &lane, deadline, headed_message);
}

cy_err_t cy_respond(cy_breadcrumb_t* const breadcrumb, const cy_us_t deadline, const cy_bytes_t message)
{
    cy_err_t err = CY_ERR_ARGUMENT;
    if ((breadcrumb != NULL) && (breadcrumb->cy != NULL) && (CY_PRIO_COUNT > (size_t)breadcrumb->priority) &&
        (breadcrumb->seqno <= SEQNO40_MASK) && (deadline >= 0) && !((message.data == NULL) && (message.size > 0))) {
        err = do_respond(breadcrumb, deadline, message, header_rsp_be, 0xFF, 0); // arbitrary tag value
        breadcrumb->seqno++; // Increment always in case of partial send success.
    }
    return err;
}

typedef struct
{
    cy_future_t     base; // The key is respond_key().
    cy_us_t         deadline;
    cy_breadcrumb_t breadcrumb;
    byte_t          tag;

    cy_err_t error; // Most recently seen error. New errors overwrite old ones.

    const cy_bytes_t* data;
    cy_us_t           ack_timeout;
    cy_us_t           ack_timeout_max;
} respond_future_t;

static bool     respond_future_done(const cy_future_t* const base) { return !future_deadline_armed(base); }
static cy_err_t respond_future_error(const cy_future_t* const base) { return ((const respond_future_t*)base)->error; }

static void respond_future_timeout(cy_future_t* const base, const cy_us_t scheduled, const cy_us_t now)
{
    CY_ASSERT(scheduled <= now); // scheduler invariant
    (void)scheduled;
    respond_future_t* const self = (respond_future_t*)base;
    CY_ASSERT(self->breadcrumb.cy == base->cy);
    cy_t* const cy = base->cy;

    const bool sched_lag_error =
      (self->data != NULL) && ack_is_late(now, self->ack_timeout, self->ack_timeout_max, self->deadline);
    self->error = sched_lag_error ? CY_ERR_LAG : self->error; // May be overridden below.

    // Check completion.
    if ((self->data == NULL) || (now >= self->deadline)) { // This is the final poll.
        future_index_remove(base, &cy->respond_futures_by_tag);
        CY_ASSERT(base->vtable->done(base)); // timer not restarted
        self->error = CY_ERR_DELIVERY;       // no response -- not delivered
        future_notify(&self->base);          // Invalidates the future. Expect disposal.
        return;
    }

    // Compute next deadline and decide if it's going to be the last attempt based on the remaining time.
    CY_ASSERT(now < self->deadline);
    self->ack_timeout          = ack_timeout_next(self->ack_timeout, self->ack_timeout_max); // exponential backoff
    const cy_us_t ack_deadline = sooner(self->ack_timeout + now, self->deadline); // manage possible scheduler lag
    const bool    last_attempt =
      ack_is_last_attempt(ack_deadline, self->ack_timeout, self->ack_timeout_max, self->deadline);
    const cy_us_t tx_deadline = last_attempt ? self->deadline : ack_deadline;
    CY_ASSERT(ack_deadline > now);

    // Send the message.
    const byte_t   log_timeout = us_to_log_timeout(self->deadline - now);
    const cy_err_t er = do_respond(&self->breadcrumb, tx_deadline, *self->data, header_rsp_rel, self->tag, log_timeout);
    ON_ASYNC_ERROR_IF(cy, NULL, er);
    self->error = (er != CY_OK) ? er : self->error; // Send errors are strong, overriding lag errors.

    // Schedule the next poll event.
    // If there is going to be another attempt, schedule the next timeout to fire when it's time to transmit;
    // otherwise, if this is the last attempt, we will only need to get back to this state at the final deadline.
    // If there will be no more attempts, we don't need to keep the payload, so we should free it early.
    if (last_attempt) {
        bytes_undup(cy, self->data); // Release memory ASAP, no longer going to need it.
        self->data = NULL;
    }
    future_deadline_arm(base, tx_deadline);

    // Notify if any errors occurred, but we are not done yet.
    if ((er != CY_OK) || sched_lag_error) {
        CY_ASSERT(self->error != CY_OK);
        CY_ASSERT(!base->vtable->done(base)); // Not done yet -- timer pending.
        future_notify(&self->base);           // Invalidates the future. Expect disposal.
    }
}

static void respond_future_dispose(cy_future_t* const base)
{
    cy_t* const cy = base->cy;
    future_deadline_disarm(base); // idempotent
    if (future_indexed(base, cy->respond_futures_by_tag)) {
        future_index_remove(base, &cy->respond_futures_by_tag);
    }
    bytes_undup(cy, ((respond_future_t*)base)->data); // NULL-safe
    mem_free(base->cy, base);
}

static const cy_future_vtable_t respond_future_vtable = { .done    = respond_future_done,
                                                          .error   = respond_future_error,
                                                          .timeout = respond_future_timeout,
                                                          .dispose = respond_future_dispose };

static void respond_future_on_ack(respond_future_t* const self, const bool positive_ack)
{
    cy_t* const cy = self->base.cy;
    CY_ASSERT(!self->base.vtable->done(&self->base));
    self->error = positive_ack ? CY_OK : CY_ERR_NACK; // Overwrite previous error -- assume it has been seen.
    future_deadline_disarm(&self->base);
    future_index_remove(&self->base, &cy->respond_futures_by_tag);
    bytes_undup(cy, self->data);
    self->data = NULL;
    future_notify(&self->base); // Invalidates the future. Expect finalization call.
}

static uint64_t respond_key(const uint64_t remote_id,
                            const uint64_t message_tag,
                            const uint64_t hash,
                            const uint64_t seqno,
                            const byte_t   tag)
{
    CY_ASSERT(seqno <= SEQNO40_MASK);
    // This simple and fast hash should suffice. We could use rapidhash but it's likely an overkill.
    // Message tag and seqno change their LSb quickly, which is why we shift seqno to the left (it's only 40 bits wide).
    // The tag is shifted left for the same reason -- we want it to reside in the area where bits are mostly static.
    return remote_id ^ message_tag ^ hash ^ (seqno << 16U) ^ ((uint64_t)tag << 56U);
}

cy_future_t* cy_respond_reliable(cy_breadcrumb_t* const breadcrumb, const cy_us_t deadline, const cy_bytes_t message)
{
    if ((breadcrumb == NULL) || (breadcrumb->cy == NULL) || (CY_PRIO_COUNT <= (size_t)breadcrumb->priority) ||
        (breadcrumb->seqno > SEQNO40_MASK) || (deadline < 0) || ((message.data == NULL) && (message.size > 0))) {
        return NULL;
    }
    cy_t* const cy = breadcrumb->cy;

    // Prepare the future.
    respond_future_t* const fut = future_new(cy, &respond_future_vtable, sizeof(respond_future_t));
    if (fut == NULL) {
        return NULL;
    }
    fut->deadline   = deadline;
    fut->breadcrumb = *breadcrumb; // Sample the original breadcrumb with the correct seqno.

    // Compute the timings but don't arm the timer yet because transmission may still fail.
    // The transmission deadline of each attempt equals the next attempt time such that we don't enqueue duplicates.
    // The last attempt can take all of the remaining time.
    // If the application gave us a deadline that's too tight, that's on them -- we will still try hoping for the best.
    // Remember that the given deadline is a strict limit that we are not allowed to exceed.
    fut->ack_timeout           = derive_ack_timeout(cy, breadcrumb->priority, cy->ack_timeout_max);
    fut->ack_timeout_max       = cy->ack_timeout_max;
    const cy_us_t now          = cy_now(cy);
    const cy_us_t ack_deadline = sooner(deadline, now + fut->ack_timeout);
    const bool    one_shot     = ack_is_last_attempt(ack_deadline, fut->ack_timeout, fut->ack_timeout_max, deadline);
    const cy_us_t tx_deadline  = one_shot ? deadline : ack_deadline;

    // If we anticipate retransmissions, copy the data. This is wasteful. There is a way to improve it though:
    // we can extend the transport API such that we could copy once into the TX queue memory and then hold it via
    // refcounting until we're done transmitting. See the old experimental libudpard implementation where we used
    // to have reliable delivery in the transport layer; we can borrow some ideas from there to minimize TX copy.
    if (!one_shot) {
        fut->data = bytes_dup(cy, message);
        if (fut->data == NULL) {
            mem_free(cy, fut);
            return NULL;
        }
    } else {
        fut->data = NULL; // Not enough time for retransmissions, no need to copy the data.
    }

    // Insert the future into the index. The key entropy is high, but there is a tiny chance of a collision,
    // which are resolved by incrementing the tag (which can be chosen arbitrarily).
    // We preserve runtime handling of that chance even though it is negligible for any practical use case.
    // If this becomes a problem, we could use 128-bit keys (this is an implementation detail that is not wire-visible)
    // or avoid hashing and just use the full stream ID tripled plus seqno as the key.
    fut->tag = 0;
    while (!future_index_insert(&fut->base,
                                &cy->respond_futures_by_tag,
                                respond_key(breadcrumb->remote_id, //
                                            breadcrumb->message_tag,
                                            breadcrumb->topic_hash,
                                            breadcrumb->seqno,
                                            fut->tag))) {
        if (fut->tag == 0xFF) { // practically unreachable
            bytes_undup(cy, fut->data);
            mem_free(cy, fut);
            CY_TRACE(cy, "🙀 Tag variability exhausted, this is impossible");
            return NULL;
        }
        fut->tag++;
    }

    // Once the fallible operations are done, transmit.
    const byte_t   log_timeout = us_to_log_timeout(deadline - now);
    const cy_err_t res         = do_respond(breadcrumb, tx_deadline, message, header_rsp_rel, fut->tag, log_timeout);
    breadcrumb->seqno++; // Sampled breadcrumb copy has now diverged. Increment always in case of partial send success.
    if (res != CY_OK) {
        future_index_remove(&fut->base, &cy->respond_futures_by_tag);
        bytes_undup(cy, fut->data); // No-op if NULL.
        mem_free(cy, fut);
        return NULL;
    }

    // Complete the infallible steps.
    future_deadline_arm(&fut->base, tx_deadline);
    return (cy_future_t*)fut;
}

// =====================================================================================================================
//                                                  NODE & TOPIC
// =====================================================================================================================

static void topic_destroy(cy_topic_t* const topic)
{
    CY_ASSERT((topic != NULL) && (topic->cy != NULL));
    CY_ASSERT(topic->pub_count == 0);
    CY_ASSERT(topic->pub_futures_by_tag == NULL);
    CY_ASSERT(topic->couplings == NULL); // removed when unsubscribed
    cy_t* const cy = topic->cy;
    CY_TRACE(cy, "🗑️ %s", topic_repr(topic).str);

    // Ensure no gossip callback can run while we are tearing down storage it may touch.
    unschedule_gossip(topic);
    diag_topic_destroyed(topic);

    // Release subject reader/writer from registry.
    if (topic->sub_reader != NULL) {
        reader_release(cy, topic->sub_reader);
        topic->sub_reader = NULL;
    }
    if (topic->pub_writer != NULL) {
        writer_release(cy, topic->pub_writer);
        topic->pub_writer = NULL;
    }

    // Remove subscriber associations.
    while (topic->assoc_by_remote_id != NULL) {
        association_t* const ass = CAVL2_TO_OWNER(cavl2_min(topic->assoc_by_remote_id), association_t, index_remote_id);
        CY_ASSERT(ass != NULL);
        CY_ASSERT(ass->pending_count == 0);
        association_forget(topic, ass);
    }
    CY_ASSERT(topic->assoc_count == 0);

    // Remove message deduplication states.
    while (topic->sub_index_dedup_by_remote_id != NULL) {
        dedup_t* const dd = CAVL2_TO_OWNER(cavl2_min(topic->sub_index_dedup_by_remote_id), dedup_t, index_remote_id);
        CY_ASSERT(dd != NULL);
        dedup_destroy(dd, topic);
    }
    CY_ASSERT(topic->sub_list_dedup_by_recency.head == NULL);
    CY_ASSERT(topic->sub_list_dedup_by_recency.tail == NULL);

    // The application must destroy pending futures before destroying their publisher, and the topic cannot be
    // destroyed while it has a live publisher; so a non-empty index here means the application forgot.
    CY_ASSERT(topic->request_futures_by_tag == NULL);

    // Remove the ack records left behind by destroyed request futures to manage retransmissions.
    while (topic->request_acks_by_expiry.head != NULL) {
        request_ack_destroy(topic, LIST_MEMBER(topic->request_acks_by_expiry.head, request_ack_t, expiry));
    }
    CY_ASSERT(topic->request_acks_by_expiry.tail == NULL);
    CY_ASSERT(topic->request_acks_by_tag == NULL);

    // Release gossip shard reader/writer from registry.
    if (topic->gossip_writer != NULL) {
        writer_release(cy, topic->gossip_writer);
        topic->gossip_writer = NULL;
    }
    if (topic->gossip_reader != NULL) {
        reader_release(cy, topic->gossip_reader);
        topic->gossip_reader = NULL;
    }

    // Delist and deindex.
    if (cy->topic_iter == topic) {
        cy->topic_iter = cy_topic_iter_next(topic);
    }
    delist(&cy->list_implicit, &topic->list_implicit);
    //
    cavl2_remove_if(&cy->topics_by_subject_id, &topic->index_subject_id);
    CY_ASSERT(cavl2_is_inserted(cy->topics_by_hash, &topic->index_hash));
    cavl2_remove(&cy->topics_by_hash, &topic->index_hash);
    //
    if (topic->index_name != NULL) {
        wkv_del(&cy->topics_by_name, topic->index_name);
        topic->index_name = NULL;
    }

    // Free the memory.
    mem_free(cy, topic->name);
    topic->name = NULL;
    mem_free(cy, topic);
}

static bool is_prime_u32(const uint32_t n)
{
    if ((n <= 2U) || ((n & 1U) == 0U)) {
        return n == 2U;
    }
    for (uint32_t d = 3U; d <= (n / d); d += 2U) {
        if ((n % d) == 0U) {
            return false;
        }
    }
    return true;
}

static bool is_valid_subject_id_modulus(const uint32_t modulus)
{
    if ((modulus < CY_SUBJECT_ID_MODULUS_16bit) || (modulus > (UINT32_MAX - (uint32_t)CY_SUBJECT_ID_PINNED_MAX)) ||
        !is_prime_u32(modulus) || (modulus % 4U != 3U)) {
        return false;
    }
    const uint32_t max_subject_id       = CY_SUBJECT_ID_MAX(modulus);
    const uint64_t broadcast_subject_id = (UINT64_C(1) << ((uint_fast8_t)log2_floor(max_subject_id) + 1U)) - 1U;
    const uint64_t shard_min_subject_id = (uint64_t)max_subject_id + 1U;
    if (broadcast_subject_id <= shard_min_subject_id) {
        return false;
    }
    return (broadcast_subject_id - shard_min_subject_id) < modulus;
}

static void destroy_disposed_subscribers(cy_t* const cy)
{
    while (!wkv_is_empty(&cy->subscribers_by_name)) {
        const wkv_node_t* const node = wkv_at(&cy->subscribers_by_name, 0);
        CY_ASSERT((node != NULL) && (node->value != NULL));
        subscriber_root_t* const root = (subscriber_root_t*)node->value;
        CY_ASSERT((root != NULL) && (root->head != NULL));
        subscriber_t* const sub = root->head;
        CY_ASSERT(sub->disposed);
        if (!sub->disposed) {
            break;
        }
        subscriber_destroy(sub);
    }
}

static cy_us_t olga_now(olga_t* const sched) { return cy_now((cy_t*)sched->user); }

// Empty if there are no tokens left.
static cy_str_t token_next(cy_str_t* const rest)
{
    while ((rest->len > 0U) && is_whitespace(rest->str[0])) {
        rest->str++;
        rest->len--;
    }
    cy_str_t out = { .len = 0U, .str = rest->str };
    while ((rest->len > 0U) && !is_whitespace(rest->str[0])) {
        rest->str++;
        rest->len--;
        out.len++;
    }
    return out;
}

// The API guarantees that the last namespace takes precedence, same as cy_remap().
static cy_str_t remap_parse_namespace(cy_str_t remap)
{
    cy_str_t out = { .len = 0U, .str = NULL };
    for (cy_str_t token = token_next(&remap); token.len > 0U; token = token_next(&remap)) {
        if (token.str[0] == '=') {
            out = (cy_str_t){ .len = token.len - 1U, .str = &token.str[1] };
        }
    }
    return out;
}

// Given conflicting entries, the last one takes precedence.
static cy_err_t remap_parse(cy_t* const cy, cy_str_t remap)
{
    for (cy_str_t token = token_next(&remap); token.len > 0U; token = token_next(&remap)) {
        size_t eq = 0U;
        while ((eq < token.len) && (token.str[eq] != '=')) {
            eq++;
        }
        if ((eq == 0U) || (eq >= token.len)) {
            continue; // Either a namespace or malformed.
        }
        const cy_str_t from = { .len = eq, .str = token.str };
        const cy_str_t to   = { .len = token.len - eq - 1U, .str = &token.str[eq + 1U] };
        if (cy_remap(cy, from, to) == CY_ERR_MEMORY) { // Other errors indicate an invalid pair, which is ignored.
            return CY_ERR_MEMORY;                      // The only hard stop is a memory error.
        }
    }
    return CY_OK;
}

cy_t* cy_new(cy_platform_t* const platform, const cy_str_t home, const cy_str_t remap)
{
    if ((platform == NULL) || (platform->vtable == NULL) || (platform->cy != NULL) ||
        !is_valid_subject_id_modulus(platform->subject_id_modulus) || (home.len == 0) || (home.str == NULL) ||
        !str_valid(remap)) {
        return NULL;
    }

    // Normalize and validate the names. Subsequent normalization will certainly succeed.
    const cy_str_t name_space = remap_parse_namespace(remap);
    const size_t   home_len   = name_normalized_len(home);
    const size_t   ns_len     = name_normalized_len(name_space);
    if ((home_len == 0) || (home_len > CY_TOPIC_NAME_MAX) || (ns_len > CY_TOPIC_NAME_MAX)) { // home required
        return NULL;
    }

    // Allocate the memory for the struct and the names in a single chunk, include NUL terminators.
    cy_t* const cy = platform->vtable->realloc(platform, NULL, sizeof(cy_t) + home_len + ns_len + 2);
    if (cy == NULL) {
        return NULL;
    }
    memset(cy, 0, sizeof(cy_t) + home_len + ns_len + 2); // Zero the entire allocation incl. NUL terminators.
    cy->home = name_normalize(home, home_len, (char*)cy + sizeof(cy_t));
    cy->ns   = name_normalize(name_space, ns_len, (char*)cy + sizeof(cy_t) + home_len + 1);
    CY_ASSERT((cy->home.str != NULL) && (cy->home.len == home_len) && (cy->home.str[cy->home.len] == '\0'));
    CY_ASSERT((cy->ns.str != NULL) && (cy->ns.len == ns_len) && (cy->ns.str[cy->ns.len] == '\0'));

    cy->platform = platform;
    platform->cy = cy;
    olga_init(&cy->olga, cy, olga_now);

    wkv_init(&cy->topics_by_name, &wkv_realloc);
    cy->topics_by_name.context = cy;
    cy->topics_by_name.sub_one = cy_name_one;
    cy->topics_by_name.sub_any = cy_name_any;

    cy->topics_by_hash       = NULL;
    cy->topics_by_subject_id = NULL;

    cy->list_implicit = LIST_EMPTY;

    wkv_init(&cy->subscribers_by_name, &wkv_realloc);
    cy->subscribers_by_name.context = cy;
    cy->subscribers_by_name.sub_one = cy_name_one;
    cy->subscribers_by_name.sub_any = cy_name_any;

    wkv_init(&cy->subscribers_by_pattern, &wkv_realloc);
    cy->subscribers_by_pattern.context = cy;
    cy->subscribers_by_pattern.sub_one = cy_name_one;
    cy->subscribers_by_pattern.sub_any = cy_name_any;

    wkv_init(&cy->remap, &wkv_realloc);
    cy->remap.context = cy;
    cy->remap.sub_one = cy_name_one;
    cy->remap.sub_any = cy_name_any;

    if (remap_parse(cy, remap) != CY_OK) {
        cy_destroy(cy);
        return NULL;
    }

    cy->respond_futures_by_tag = NULL;

    unicast_grow_extent(cy, CY_AUX_SUBJECT_EXTENT); // Increased later by publishers and subscribers.

    cy->ts_started = platform->vtable->now(platform);
    cy_ack_timeout_default_set(cy, 0, 0);

    cy->gossip_period           = 5 * MEGA;
    cy->gossip_urgent_delay_max = 10 * KILO;
    cy->gossip_broadcast_ratio  = 10;

    const uint32_t broadcast_subject_id =
      (uint32_t)((1ULL << (byte_t)(log2_floor(CY_SUBJECT_ID_MAX(platform->subject_id_modulus)) + 1)) - 1U);
    cy->gossip_shard_count = broadcast_subject_id - (CY_SUBJECT_ID_MAX(platform->subject_id_modulus) + 1U);
    CY_ASSERT((cy->gossip_shard_count > 0) && (cy->gossip_shard_count < platform->subject_id_modulus)); // sanity

    // Set up the broadcast subject readers/writers.
    cy->broad_reader =
      cy->platform->vtable->subject_reader_new(cy->platform, broadcast_subject_id, CY_AUX_SUBJECT_EXTENT);
    if (cy->broad_reader == NULL) {
        cy_destroy(cy);
        return NULL;
    }
    cy->broad_reader->subject_id = broadcast_subject_id;
    cy->broad_reader->extent     = CY_AUX_SUBJECT_EXTENT;

    cy->broad_writer = cy->platform->vtable->subject_writer_new(cy->platform, broadcast_subject_id);
    if (cy->broad_writer == NULL) {
        cy_destroy(cy);
        return NULL;
    }
    cy->broad_writer->subject_id = broadcast_subject_id;

    cy->topic_iter = NULL;
    CY_TRACE(cy,
             "🚀 ts_started=%ju subject_id_modulus=%ju home=%s ns=%s",
             (uintmax_t)cy->ts_started,
             (uintmax_t)cy->platform->subject_id_modulus,
             cy->home.str,
             cy->ns.str);
    return cy;
}

void cy_destroy(cy_t* const cy)
{
    if (cy == NULL) {
        return;
    }

    destroy_disposed_subscribers(cy);

    // Ensure the user has cleaned up beforehand.
    // We are unable to destroy user-owner objects like publishers/subscribers/futures because we don't own them.
    CY_ASSERT(wkv_is_empty(&cy->subscribers_by_name));
    CY_ASSERT(wkv_is_empty(&cy->subscribers_by_pattern));
    CY_ASSERT(cy->respond_futures_by_tag == NULL); // All pending response futures must be destroyed.

    // Remove global subject reader & writer.
    if (cy->broad_reader != NULL) {
        cy->platform->vtable->subject_reader_destroy(cy->platform, cy->broad_reader);
        cy->broad_reader = NULL;
    }
    if (cy->broad_writer != NULL) {
        cy->platform->vtable->subject_writer_destroy(cy->platform, cy->broad_writer);
        cy->broad_writer = NULL;
    }

    // Unlink the platform in case it needs to be reused.
    // Do this early such that callback paths cannot observe a half-destroyed instance through platform->cy.
    cy_platform_t* const platform = cy->platform;
    if (platform != NULL) {
        platform->cy = NULL;
    }

    // There may still be implicit topics left, but they must have no user-owned entities attached anymore.
    while (cy->topics_by_hash != NULL) {
        cy_topic_t* const topic = cy_topic_iter_first(cy);
        CY_ASSERT(topic != NULL);
        CY_ASSERT(topic->pub_futures_by_tag == NULL); // Caller must destroy futures.
        CY_ASSERT(topic->pub_count == 0);             // Caller must destroy publishers.
        CY_ASSERT(topic->couplings == NULL);          // Caller must destroy subscribers.
        CY_ASSERT(is_implicit(topic));
        topic_destroy(topic);
    }
    CY_ASSERT(wkv_is_empty(&cy->topics_by_name));
    CY_ASSERT(cy->writers == NULL); // All writer registry entries released by topic_destroy.
    CY_ASSERT(cy->readers == NULL); // All reader registry entries released by topic_destroy.

    // Drain the remap table: the to-string values are owned by this cy_t and must be freed here.
    while (!wkv_is_empty(&cy->remap)) {
        wkv_node_t* const n = wkv_at(&cy->remap, 0);
        CY_ASSERT((n != NULL) && (n->value != NULL));
        mem_free(cy, n->value);
        wkv_del(&cy->remap, n);
    }

    // Cleanup done, release the memory. Home and ns are embedded in the same allocation.
    mem_free(cy, cy);
}

cy_str_t cy_home(const cy_t* const cy) { return (cy != NULL) ? cy->home : str_invalid; }
cy_str_t cy_namespace(const cy_t* const cy) { return (cy != NULL) ? cy->ns : str_invalid; }

// Returns next deadline or INT64_MAX.
static cy_us_t poll(cy_t* const cy, cy_us_t* const out_now)
{
    const olga_spin_result_t spin_result = olga_spin(&cy->olga);
    const cy_us_t            now         = (spin_result.now == BIG_BANG) ? cy_now(cy) : spin_result.now;
    retire_expired_implicit_topics(cy, now);
    *out_now = now;

    // Topic iteration -- one at a time for managing non-time-critical stale states with minimal costs.
    if (cy->topic_iter == NULL) {
        cy->topic_iter = cy_topic_iter_first(cy);
    }
    if (cy->topic_iter != NULL) {
        dedup_drop_stale(cy->topic_iter, now);
        request_ack_drop_stale(cy->topic_iter, now);
        // Do we accept the full subscriber scan here?
        const cy_topic_coupling_t* cpl = cy->topic_iter->couplings;
        while (cpl != NULL) {
            subscriber_t* sub = cpl->root->head;
            while (sub != NULL) {
                reordering_drop_stale(sub, now);
                sub = sub->next;
            }
            cpl = cpl->next;
        }
        cy->topic_iter = cy_topic_iter_next(cy->topic_iter);
    }
    return spin_result.next_deadline;
}

cy_err_t cy_spin_until(cy_t* const cy, const cy_us_t deadline)
{
    if (cy == NULL) {
        return CY_ERR_ARGUMENT;
    }
    cy_us_t  now  = 0; // do a non-blocking spin first, block starting from the second
    cy_us_t  next = 0;
    cy_err_t err  = CY_OK;
    do {
        const cy_us_t wait_deadline = sooner(deadline, sooner(next, now + (5 * KILO)));
        err                         = cy->platform->vtable->spin(cy->platform, wait_deadline);
        next                        = poll(cy, &now);
    } while ((now < deadline) && (err == CY_OK));
    return err;
}

cy_us_t cy_now(const cy_t* const cy)
{
    const cy_us_t out = cy->platform->vtable->now(cy->platform);
    CY_ASSERT(out >= 0);
    return out;
}

cy_us_t cy_uptime(const cy_t* const cy) { return cy_now(cy) - cy->ts_started; }

cy_resolved_t cy_resolve(const cy_t* const cy, const cy_str_t name, const size_t dest_size, char* const dest)
{
    if (cy == NULL) {
        return (cy_resolved_t){ .name = str_invalid, .pin = UINT16_MAX };
    }
    return cy_name_resolve(&cy->remap, name, cy_namespace(cy), cy_home(cy), dest_size, dest);
}

cy_err_t cy_remap(cy_t* const cy, const cy_str_t from, const cy_str_t to)
{
    if ((cy == NULL) || !str_valid(from) || !str_valid(to) || (from.len == 0U)) {
        return CY_ERR_ARGUMENT;
    }

    // Normalize the `from` lookup key. The lookup at apply time also normalizes the user's input through
    // the same path, so the integrator's spelling does not need to match the application's exactly (extra
    // slashes, leading/trailing slashes are all collapsed). Pinning of `from` is unspecified behavior.
    char           from_buf[CY_TOPIC_NAME_MAX + 1U];
    const cy_str_t from_norm = name_normalize(from, sizeof(from_buf), from_buf);
    if ((from_norm.str == NULL) || (from_norm.len == 0U)) {
        return CY_ERR_NAME;
    }

    // Validate `to`. It is stored verbatim (no normalization) so that absolute (`/...`) and homeful (`~/...`)
    // paths are preserved for the apply-time `name_resolve_construct` substitution.
    // Char-set validation is done via `name_normalized_len`; we discard the normalized length itself.
    // Pinned patterns are rejected here because cy_name_resolve would reject them at apply time anyway.
    uint16_t       to_pin      = UINT16_MAX;
    const cy_str_t to_unpinned = name_consume_pin_suffix(to, &to_pin);
    {
        char           to_buf[CY_TOPIC_NAME_MAX + 1U];
        const cy_str_t to_norm = name_normalize(to_unpinned, sizeof(to_buf), to_buf);
        if ((to_norm.str == NULL) || (to_norm.len == 0U)) {
            return CY_ERR_NAME;
        }
    }
    const bool verbatim = name_is_verbatim(to_unpinned);
    const bool pinned   = to_pin <= CY_SUBJECT_ID_PINNED_MAX;
    if (pinned && !verbatim) {
        return CY_ERR_NAME;
    }

    // Allocate the verbatim copy of `to` before touching the wkv so an OOM can be rolled back cleanly.
    char* const new_to = (char*)mem_alloc(cy, to.len + 1U);
    if (new_to == NULL) {
        return CY_ERR_MEMORY;
    }
    if (to.len > 0U) {
        memcpy(new_to, to.str, to.len);
    }
    new_to[to.len] = '\0';

    // Insert or find the node. On OOM, free the new copy and leave the table unchanged.
    wkv_node_t* const node = wkv_set(&cy->remap, from_norm);
    if (node == NULL) {
        mem_free(cy, new_to);
        return CY_ERR_MEMORY;
    }
    mem_free(cy, node->value); // Overwrite the old value, if any; NULL is safe.
    node->value = new_to;
    return CY_OK;
}

cy_err_t cy_unremap(cy_t* const cy, const cy_str_t from)
{
    if ((cy == NULL) || !str_valid(from) || (from.len == 0U)) {
        return CY_ERR_ARGUMENT;
    }
    char           from_buf[CY_TOPIC_NAME_MAX + 1U];
    const cy_str_t from_norm = name_normalize(from, sizeof(from_buf), from_buf);
    if ((from_norm.str == NULL) || (from_norm.len == 0U)) {
        return CY_ERR_NAME;
    }
    wkv_node_t* const node = wkv_get(&cy->remap, from_norm);
    if (node != NULL) {
        mem_free(cy, node->value);
        wkv_del(&cy->remap, node);
    }
    return CY_OK;
}

cy_topic_t* cy_topic_find_by_name(const cy_t* const cy, const cy_str_t name)
{
    const wkv_node_t* const node  = wkv_get(&cy->topics_by_name, name);
    cy_topic_t* const       topic = (node != NULL) ? (cy_topic_t*)node->value : NULL;
    CY_ASSERT(topic == cy_topic_find_by_hash(cy, rapidhash(name.str, name.len)));
    return topic;
}

cy_topic_t* cy_topic_find_by_hash(const cy_t* const cy, const uint64_t hash)
{
    CY_ASSERT(cy != NULL);
    cy_topic_t* const topic = (cy_topic_t*)cavl2_find(cy->topics_by_hash, &hash, &cavl_comp_topic_hash);
    CY_ASSERT((topic == NULL) || (topic->hash == hash));
    return topic;
}

cy_topic_t* cy_topic_iter_first(const cy_t* const cy) { return (cy_topic_t*)cavl2_min(cy->topics_by_hash); }
cy_topic_t* cy_topic_iter_next(cy_topic_t* const topic) { return (cy_topic_t*)cavl2_next_greater(&topic->index_hash); }

cy_str_t cy_topic_name(const cy_topic_t* const topic)
{
    // The name index is absent while a topic is being torn down, and in tests that synthesize bare topic objects.
    if ((topic != NULL) && (topic->index_name != NULL)) {
        return (cy_str_t){ .len = topic->index_name->key_len, .str = topic->name };
    }
    return (cy_str_t){ .len = 0, .str = "" };
}
uint64_t cy_topic_hash(const cy_topic_t* const topic) { return (topic != NULL) ? topic->hash : UINT64_MAX; }
cy_t*    cy_topic_owner(const cy_topic_t* const topic) { return (topic != NULL) ? topic->cy : NULL; }

cy_user_context_t* cy_topic_user_context(cy_topic_t* const topic)
{
    return (topic != NULL) ? &topic->user_context : NULL;
}

// =====================================================================================================================
//                                              PLATFORM LAYER INTERFACE
// =====================================================================================================================

static void on_message_ack(cy_t* const       cy,
                           cy_topic_t* const topic,
                           const uint64_t    tag,
                           const cy_us_t     ts,
                           const bool        positive,
                           const cy_lane_t   lane)
{
    CY_ASSERT(topic != NULL);

    // Protect against acks that are clearly invalid, so that we don't blow up the association set unnecessarily.
    // The max lag limits the oldest ack we can accept; it is chosen to be large enough to fit any valid use case.
    const uint64_t seqno = tag - topic->pub_tag_baseline;
    if ((seqno >= topic->pub_seqno) || ((topic->pub_seqno - seqno) > SESSION_COUNTER_MAX_BACKWARD_LAG)) {
        return; // We haven't published this seqno -- probably misdelivered ACK or wrong tag (e.g., from prior run).
    }

    // Update the subscriber association set. By design we don't require a pending future for this to work.
    // Associations are destroyed only by the futures when a publish outcome is known, unless the remote tells us
    // explicitly that it has no matching subscribers by sending a NACK.
    association_factory_context_t fac = { .topic = topic, .remote_id = lane.id };
    association_t* const ass = CAVL2_TO_OWNER(cavl2_find_or_insert(&topic->assoc_by_remote_id, // ---------------
                                                                   &lane.id,
                                                                   association_cavl_compare,
                                                                   &fac,
                                                                   positive ? association_cavl_factory : NULL),
                                              association_t,
                                              index_remote_id);
    if (ass != NULL) {
        // Update the state of the local subscriber association.
        // NACK for an association that is not currently used by any publisher future allows immediate removal.
        CY_ASSERT(topic->assoc_count > 0);
        ass->last_seen   = ts;
        ass->unicast_ctx = lane.ctx;       // Always update the latest return path discovery state.
        if (seqno >= ass->seqno_witness) { // Prevent delayed acks from overwriting newer states.
            ass->slack         = positive ? 0 : topic->assoc_slack_limit;
            ass->seqno_witness = seqno;
            if (!positive && (ass->pending_count == 0)) {
                ass->slack = 0;
                association_forget(topic, ass);
                return; // It is certain that no future is using this association, safe to remove & quit.
            }
        }
        CY_ASSERT(positive || (ass->pending_count > 0) || (seqno < ass->seqno_witness));
    } else if (positive) {
        // The message is delivered regardless, so the future must be notified.
        ON_ASYNC_ERROR(cy, topic, CY_ERR_MEMORY);
    } else {
        CY_TRACE(cy,
                 "⛓ %s NACK unassociated N%016ju tag=%016ju: unsubscribed, dup, or remote error",
                 topic_repr(topic).str,
                 (uintmax_t)lane.id,
                 (uintmax_t)tag);
        return;
    }

    // There are futures that might be interested.
    publish_future_t* const future = (publish_future_t*)future_index_lookup(topic->pub_futures_by_tag, tag);
    if (future != NULL) {
        publish_future_on_ack(future, lane.id, positive);
    }
}

static cy_err_t send_ack(cy_t* const cy, const cy_lane_t lane, const byte_t header[HEADER_BYTES])
{
    // Acks are small, so they can wait for the network until the next retransmission is due. The deadline must be
    // counted from the current time because the message timestamp is that of its first frame, which may be old.
    const cy_us_t deadline = cy_now(cy) + cy->ack_timeout_max;
    return cy->platform->vtable->unicast(
      cy->platform, &lane, deadline, (cy_bytes_t){ .size = HEADER_BYTES, .data = header });
}

static void send_message_ack(cy_t* const       cy,
                             cy_topic_t* const topic, // May be NULL.
                             const cy_lane_t   lane,
                             const uint64_t    tag,
                             const uint64_t    topic_hash,
                             const bool        positive)
{
    byte_t header[HEADER_BYTES] = { (byte_t)(positive ? header_msg_ack : header_msg_nack) };
    (void)serialize_u64(&header[8], topic_hash);
    (void)serialize_u64(&header[16], tag);
    ON_ASYNC_ERROR_IF(cy, topic, send_ack(cy, lane, header));
}

static void send_response_ack(cy_t* const       cy,
                              cy_topic_t* const topic, // May be NULL.
                              const cy_lane_t   lane,
                              const uint64_t    message_tag,
                              const uint64_t    seqno,
                              const byte_t      tag,
                              const uint64_t    hash,
                              const bool        positive)
{
    CY_ASSERT(seqno <= SEQNO40_MASK);
    byte_t header[HEADER_BYTES] = { (byte_t)(positive ? header_rsp_ack : header_rsp_nack), tag };
    (void)serialize_u40(&header[2], seqno);
    (void)serialize_u64(&header[8], hash);
    (void)serialize_u64(&header[16], message_tag);
    ON_ASYNC_ERROR_IF(cy, topic, send_ack(cy, lane, header));
}

void cy_on_message(cy_platform_t* const  platform,
                   const cy_lane_t       lane,
                   const uint32_t* const subject_id,
                   const cy_message_ts_t message)
{
    cy_t* const cy = platform->cy;
    CY_ASSERT((cy != NULL) && (message.timestamp >= 0));
    CY_ASSERT(message.content->refcount == 1);
    byte_t header[HEADER_BYTES] = { 0 };
    if (cy_message_read(message.content, 0, HEADER_BYTES, header) != HEADER_BYTES) {
        goto bad_message;
    }
    message_skip(message.content, HEADER_BYTES);
    const header_type_t type = (header_type_t)header[0];

    // Determine delivery scope.
    const bool unicast   = (subject_id == NULL);
    const bool multicast = !unicast && (*subject_id <= CY_SUBJECT_ID_MAX(cy->platform->subject_id_modulus));
    const bool broadcast = !unicast && (*subject_id == cy->broad_reader->subject_id);

    // This is the central entry point for all incoming messages. It's complex but there's an advantage to keeping the
    // central dispatch logic in one place because of the tight coupling between different parts of the stack.
    switch (type) {
        case header_msg_be:
        case header_msg_rel: {
            const int8_t lage = (int8_t)header[3];
            if ((lage < LAGE_MIN) || (lage > LAGE_MAX)) {
                goto bad_message;
            }
            const uint32_t    evictions = deserialize_u32(&header[4]);
            const uint64_t    hash      = deserialize_u64(&header[8]);
            cy_topic_t* const topic     = cy_topic_find_by_hash(cy, hash);
            const bool        reliable  = type == header_msg_rel;
            if (multicast &&
                (topic_subject_id_impl(hash, evictions, cy->platform->subject_id_modulus) != *subject_id)) {
                CY_TRACE(cy, "🫣 Inline CRDT gossip inconsistent with chosen subject, suspect publisher malfunction");
                goto bad_message;
            }
            const uint64_t tag = deserialize_u64(&header[16]);
            // Process the message if the topic is known.
            bool accepted = false;
            if (topic != NULL) {
                CY_ASSERT((topic->sub_reader == NULL) ||
                          (topic_subject_id(topic) == topic->sub_reader->handle->subject_id));
                // We have the topic, which may or may not be using the same subject-ID. If we use this subject-ID
                // for another topic, then it constitutes both a divergence and a collision. The correct handling
                // is to address the divergence by either moving the local topic if the gossiped state is newer,
                // or by urgent gossiping the current state if it is newer to let the remote adjust. Refer to the
                // formal model/verification for explanation on why attempting to repair the collision directly
                // in this case is detrimental for CRDT convergence; see the issue titled "Collisions caused by
                // divergent topics should be ignored unless the local node loses arbitration" and the
                // AcceptGossip(remote, topics) TLA+ operator.
                // Aside from divergence handling, we also use this opportunity to sync the age.
                on_gossip_known_topic(cy, message.timestamp, topic, evictions, lage, gossip_inline); // may alter topic
                accepted = on_message(cy, topic, tag, message, reliable, lane);
            } else {
                // We are using this subject for a different topic! There is an allocation collision that the
                // sender doesn't know about. One of us has to move, either our topic or the remote one;
                // the arbitration is decided by the log-age and the topic hash (for tiebreak). This logic
                // is implemented in the unknown topic handler so we just invoke it. If we lose arbitration,
                // our topic will move; if the remote loses, we will schedule urgent consensus repair gossips
                // to let everyone know that we're occupying this subject-ID and are not moving anywhere.
                on_gossip_unknown_topic(cy, message.timestamp, hash, evictions, lage);
            }
            // Must positive-ack if accepted, which can be true for new or retransmitted messages if acks are lost.
            // Negative ack are used only when we see that the remote is trying to reach us using unicast and we have
            // no subscribers on this topic (anymore) but the remote believes that we do; a negative ack is used to
            // inform the remote that it should cease delivery attempts to save work instead of waiting for timeout.
            // Note that we MUST NOT send a nack if we failed to accept the message due to reordering etc.
            const bool has_subscribers = (topic != NULL) && (topic->couplings != NULL);
            if ((reliable && accepted) || (reliable && unicast && !has_subscribers)) {
                send_message_ack(cy, topic, lane, tag, hash, accepted);
            }
            break;
        }

        case header_msg_ack:
        case header_msg_nack: {
            if (!unicast) {
                goto bad_message; // Require ACKs to be unicast only.
            }
            const uint32_t incompatibility = deserialize_u32(&header[4]);
            if (incompatibility != 0) {
                goto bad_message;
            }
            const bool        positive = type == header_msg_ack;
            const uint64_t    hash     = deserialize_u64(&header[8]);
            const uint64_t    tag      = deserialize_u64(&header[16]);
            cy_topic_t* const topic    = cy_topic_find_by_hash(cy, hash);
            if (topic != NULL) {
                on_message_ack(cy, topic, tag, message.timestamp, positive, lane);
            } else {
                CY_TRACE(cy,
                         "⚠️ Orphan message %s N%016jx T%016jx tag=%016jx",
                         positive ? "ACK" : "NACK",
                         (uintmax_t)lane.id,
                         (uintmax_t)hash,
                         (uintmax_t)tag);
            }
            break;
        }

        case header_rsp_be:
        case header_rsp_rel: {
            if (!unicast) {
                goto bad_message; // Require responses to be unicast only.
            }
            const bool     reliable    = type == header_rsp_rel;
            const byte_t   tag         = header[1];
            const uint64_t seqno       = deserialize_u40(&header[2]);
            const uint64_t hash        = deserialize_u64(&header[8]);
            const uint64_t message_tag = deserialize_u64(&header[16]);
            // If the future is available (and topic), let it decide whether to ACK or stay silent.
            // A naive solution would destroy futures immediately when the application no longer needs them
            // and nack all responses for which no live future is found, but this is not correct because in the
            // edge case when we ack a response and destroy the future immediately afterward with the subsequent loss
            // of the ack, the remote would retransmit, and the next time we will respond with a nack because the
            // future is already destroyed. There are many ways to avoid this, such as keeping a log of recently
            // acked responses, etc. Here, when the application destroys the future we hand its deduplication state
            // over to the topic as a compact record that outlives it and answers retransmits on its own.
            // Note that futures that acknowledged no responses leave no record since the outcome is always the
            // same -- always nack. This is an implementation detail that does not affect wire semantics of course.
            bool              listening = false;
            bool              accepted  = false;
            cy_topic_t* const topic     = cy_topic_find_by_hash(cy, hash);
            if (topic != NULL) {
                request_future_t* const future =
                  (request_future_t*)future_index_lookup(topic->request_futures_by_tag, message_tag);
                if (future != NULL) {
                    listening = true;
                    accepted  = request_on_response(future, seqno, message, reliable, lane);
                } else if (reliable) { // The future may be gone but its ack record may still answer for it.
                    const request_ack_t* const ack =
                      (request_ack_t*)cavl2_find(topic->request_acks_by_tag, &message_tag, request_ack_cavl_compare);
                    accepted = request_ack_test(ack, lane.id, seqno);
                }
            }
            if (reliable && (accepted || !listening)) {
                send_response_ack(cy, topic, lane, message_tag, seqno, tag, hash, accepted);
            }
            break;
        }

        case header_rsp_ack:
        case header_rsp_nack: {
            if (!unicast) {
                goto bad_message; // Require ACKs to be unicast only.
            }
            const byte_t   tag         = header[1];
            const uint64_t seqno       = deserialize_u40(&header[2]);
            const uint64_t hash        = deserialize_u64(&header[8]);
            const uint64_t message_tag = deserialize_u64(&header[16]);
            // Find the pending future, if any. If not, it could be a duplicate ack.
            const uint64_t          key    = respond_key(lane.id, message_tag, hash, seqno, tag);
            respond_future_t* const future = (respond_future_t*)future_index_lookup(cy->respond_futures_by_tag, key);
            // Do a full match check to manage possible (however unlikely) hash collisions. This is cheap.
            // This only matters if the true future is already gone, because collisions are mitigated at insertion time.
            const bool match = (future != NULL) &&                                //
                               (future->breadcrumb.remote_id == lane.id) &&       //
                               (future->breadcrumb.message_tag == message_tag) && //
                               (future->breadcrumb.topic_hash == hash) &&         //
                               (future->breadcrumb.seqno == seqno) &&             //
                               (future->tag == tag);
            if (match) {
                respond_future_on_ack(future, type == header_rsp_ack);
            } else {
                CY_TRACE(cy,
                         "⚠️ Orphan response ACK N%016jx T%016jx message_tag=%016jx seqno=%ju tag=%02x",
                         (uintmax_t)lane.id,
                         (uintmax_t)hash,
                         (uintmax_t)message_tag,
                         (uintmax_t)seqno,
                         tag);
            }
            break;
        }

        case header_gossip: {
            const uint32_t incompatibility = deserialize_u32(&header[4]);
            if (incompatibility != 0) {
                goto bad_message;
            }
            const int8_t   lage      = (int8_t)header[3];
            const uint64_t hash      = deserialize_u64(&header[8]);
            const uint32_t evictions = deserialize_u32(&header[16]);
            char           name_buf[CY_TOPIC_NAME_MAX + 1];
            const cy_str_t name = { .len = header[HEADER_BYTES - 1U], .str = name_buf };
            if ((name.len > CY_TOPIC_NAME_MAX) ||
                (cy_message_read(message.content, 0, name.len, (byte_t*)name_buf) != name.len)) {
                goto bad_message;
            }
            if ((lage < LAGE_MIN) || (lage > LAGE_MAX)) {
                goto bad_message;
            }
            const gossip_scope_t scope = unicast ? gossip_unicast : (broadcast ? gossip_broadcast : gossip_sharded);
            on_gossip(cy, message.timestamp, hash, evictions, lage, name, scope);
            break;
        }

        case header_scout: {
            if ((deserialize_u32(&header[4]) != 0) || (deserialize_u64(&header[8]) != 0)) {
                goto bad_message;
            }
            char           name_buf[CY_TOPIC_NAME_MAX + 1];
            const cy_str_t name = { .len = header[HEADER_BYTES - 1U], .str = name_buf };
            if ((name.len == 0) || (name.len > CY_TOPIC_NAME_MAX) ||
                (cy_message_read(message.content, 0, name.len, (byte_t*)name_buf) != name.len)) {
                goto bad_message;
            }
            on_scout(cy, message.timestamp, name, lane);
            break;
        }

        default:
            CY_TRACE(cy, "⚠️ Unsupported message from %016jx: header type %02d", (uintmax_t)lane.id, type);
            break;
    }
bad_message:
    cy_message_refcount_dec(message.content);
}

// =====================================================================================================================
//                                                      NAMES
// =====================================================================================================================

const char cy_name_sep        = '/';
const char cy_name_home       = '~';
const char cy_name_one        = '*';
const char cy_name_any        = '>';
const char cy_name_pin_prefix = '#';

// Accepts all printable ASCII chars except SPACE.
static bool is_valid_char(const char c) { return (c >= 33) && (c <= 126); }

static bool str_valid(const cy_str_t str) { return (str.str != NULL) || (str.len == 0U); }

static cy_str_t str_skip(const cy_str_t s, const size_t k)
{
    CY_ASSERT(str_valid(s) && (k <= s.len));
    return (cy_str_t){ .len = s.len - k, .str = &s.str[k] };
}

// Parses and strips the valid pin expression at the end, if any. Returns the shortened string.
// out_pin is set to the pin value, or UINT16_MAX if no valid pin expression is found.
// Example: `foo#123` => `foo`, out_pin=123; `foo#0` => `foo`, out_pin=0; `foo#01` => unchanged (leading zero).
static cy_str_t name_consume_pin_suffix(const cy_str_t name, uint16_t* const out_pin)
{
    CY_ASSERT((out_pin != NULL) && str_valid(name));
    *out_pin = UINT16_MAX;
    // Scan right-to-left: find '#' preceded only by decimal digits.
    size_t hash_pos = name.len;
    for (size_t i = name.len; i > 0; i--) {
        const char ch = name.str[i - 1];
        if (ch == cy_name_pin_prefix) {
            hash_pos = i - 1;
            break;
        }
        if ((ch < '0') || (ch > '9')) {
            return name;
        }
    }
    if (hash_pos >= name.len) {
        return name; // No '#' found.
    }
    const size_t n_digits = name.len - hash_pos - 1;
    if (n_digits == 0) {
        return name; // Bare '#' with no digits is not a pin expression.
    }
    if ((n_digits > 1) && (name.str[hash_pos + 1] == '0')) {
        return name; // Leading zeros are not allowed (e.g., #01, #00).
    }
    // Parse decimal left-to-right.
    uint32_t pin = 0;
    for (size_t i = hash_pos + 1; i < name.len; i++) {
        pin = (uint32_t)((pin * 10U) + (unsigned)(name.str[i] - '0'));
        if (pin > CY_SUBJECT_ID_PINNED_MAX) {
            return name; // Value exceeds the valid subject-ID range.
        }
    }
    *out_pin = (uint16_t)pin;
    return (cy_str_t){ .len = hash_pos, .str = name.str };
}

static bool name_is_verbatim(const cy_str_t name)
{
    wkv_t kv;
    wkv_init(&kv, &wkv_realloc);
    kv.sub_one = cy_name_one;
    kv.sub_any = cy_name_any;
    return !wkv_has_substitution_tokens(&kv, name);
}

static bool name_is_homeful(const cy_str_t n)
{
    return (n.str != NULL) && (n.len >= 1) && (n.str[0] == cy_name_home) && ((n.len == 1) || (n.str[1] == cy_name_sep));
}

static bool name_is_absolute(const cy_str_t n) { return (n.str != NULL) && (n.len >= 1) && (n.str[0] == cy_name_sep); }

// Returns the length of the normalized string, or SIZE_MAX if the input contains invalid characters.
static size_t name_normalized_len(const cy_str_t name)
{
    CY_ASSERT(str_valid(name));
    size_t out_len     = 0U;
    bool   pending_sep = false;
    for (size_t i = 0; i < name.len; i++) {
        const char c = name.str[i];
        if (!is_valid_char(c)) {
            return SIZE_MAX;
        }
        if (c == cy_name_sep) {
            pending_sep = out_len > 0U; // skip duplicate and leading separators
            continue;
        }
        if (pending_sep) {
            pending_sep = false;
            out_len++;
        }
        out_len++;
    }
    return out_len;
}

static void name_copy_normalized_forward(const cy_str_t name, char* const dest)
{
    CY_ASSERT(str_valid(name) && (dest != NULL));
    char* out         = dest;
    bool  pending_sep = false;
    for (size_t i = 0; i < name.len; i++) {
        const char c = name.str[i];
        CY_ASSERT(is_valid_char(c));
        if (c == cy_name_sep) {
            pending_sep = out > dest; // skip duplicate and leading separators
            continue;
        }
        if (pending_sep) {
            *out++      = cy_name_sep;
            pending_sep = false;
        }
        *out++ = c;
    }
}

// Exact in-place normalization is supported; arbitrary partial overlap is not guaranteed.
static cy_str_t name_normalize(const cy_str_t part, const size_t dest_size, char* const dest)
{
    CY_ASSERT(((part.str != NULL) || (part.len == 0U)) && (dest != NULL));
    const size_t len = name_normalized_len(part);
    if ((len == SIZE_MAX) || (len > dest_size)) {
        return str_invalid;
    }
    name_copy_normalized_forward(part, dest);
    return (cy_str_t){ .len = len, .str = dest };
}

cy_str_t cy_name_join(const cy_str_t left, const cy_str_t right, const size_t dest_size, char* const dest)
{
    if ((dest == NULL) || !str_valid(left) || !str_valid(right)) {
        return str_invalid;
    }
    const size_t left_len  = name_normalized_len(left);
    const size_t right_len = name_normalized_len(right);
    if ((left_len == SIZE_MAX) || (right_len == SIZE_MAX)) {
        return str_invalid;
    }
    const size_t sep_len       = ((left_len > 0U) && (right_len > 0U)) ? 1U : 0U;
    const size_t right_offset  = left_len + sep_len;
    const size_t joined_length = right_offset + right_len;
    if (joined_length > dest_size) {
        return str_invalid;
    }
    if ((right.str == dest) && (right_len > 0U)) {
        name_copy_normalized_forward(right, dest);
        memmove(&dest[right_offset], dest, right_len);
    }
    if (left_len > 0U) {
        name_copy_normalized_forward(left, dest);
    }
    if (sep_len > 0U) {
        dest[left_len] = cy_name_sep;
    }
    if ((right_len > 0U) && (right.str != dest)) {
        name_copy_normalized_forward(right, &dest[right_offset]);
    }
    return (cy_str_t){ .len = joined_length, .str = dest };
}

static cy_str_t name_resolve_construct(const cy_str_t name,
                                       cy_str_t       name_space,
                                       const cy_str_t home,
                                       const size_t   dest_size,
                                       char*          dest)
{
    CY_ASSERT(str_valid(name) && str_valid(name_space) && str_valid(home) && (dest != NULL));
    if (name_is_absolute(name)) {
        return name_normalize(name, dest_size, dest);
    }
    if (name_is_homeful(name)) {
        return cy_name_join(home, str_skip(name, 1), dest_size, dest);
    }
    if (name_is_homeful(name_space)) {
        name_space = cy_name_join(home, str_skip(name_space, 1), dest_size, dest);
    }
    return cy_name_join(name_space, name, dest_size, dest);
}

cy_resolved_t cy_name_resolve(const wkv_t* const remap,
                              const cy_str_t     name,
                              const cy_str_t     name_space,
                              const cy_str_t     home,
                              const size_t       dest_size,
                              char* const        dest)
{
    if ((dest == NULL) || !str_valid(name) || !str_valid(name_space) || !str_valid(home)) {
        return (cy_resolved_t){ .name = str_invalid, .pin = UINT16_MAX };
    }

    // Remap applied before ns/home resolution, on the (normalized, pin-free) raw user input.
    // Pre-strip the user's pin so that pinned queries can still match unpinned `from` keys,
    // and so that the user's pin is available as a fallback if no rule matches.
    uint16_t       user_pin       = UINT16_MAX;
    const cy_str_t name_unpinned  = name_consume_pin_suffix(name, &user_pin);
    cy_str_t       effective_name = name_unpinned;
    uint16_t       effective_pin  = user_pin;
    if (name_normalized_len(name_unpinned) == 0U) {
        return (cy_resolved_t){ .name = str_invalid, .pin = UINT16_MAX };
    }
    if ((remap != NULL) && !wkv_is_empty(remap)) {
        // Normalize the lookup key so the integrator's `from` matches the user's input regardless of minor
        // syntactic variations (extra slashes, leading/trailing slashes). Stored `from` keys are normalized too.
        char           lookup_buf[CY_TOPIC_NAME_MAX + 1U];
        const cy_str_t lookup_key = name_normalize(name_unpinned, sizeof(lookup_buf), lookup_buf);
        if (lookup_key.str != NULL) {
            const wkv_node_t* const node = wkv_get(remap, lookup_key);
            if (node != NULL) {
                // A rule matched: substitute the stored `to` for the user's name and discard the user's pin
                // (per the spec, the matched rule's pin — present or absent — wins outright).
                const char* const stored = (const char*)node->value;
                const cy_str_t    to_str = { .len = strlen(stored), .str = stored };
                effective_name           = name_consume_pin_suffix(to_str, &effective_pin);
            }
        }
    }
    if (name_normalized_len(effective_name) == 0U) {
        return (cy_resolved_t){ .name = str_invalid, .pin = UINT16_MAX };
    }

    // Run the standard ns/home expansion on whatever name we ended up with (user's input or matched `to`).
    // The `to` may itself be absolute (`/...`), homeful (`~/...`), or relative — name_resolve_construct
    // handles each correctly because the substitution happens at the same level as a normal user input.
    const cy_str_t res = name_resolve_construct(effective_name, name_space, home, dest_size, dest);
    if ((res.str == NULL) || (res.len == 0U) || (res.len > CY_TOPIC_NAME_MAX)) {
        return (cy_resolved_t){ .name = str_invalid, .pin = UINT16_MAX };
    }
    // Pinned topic names cannot be patterns. This catches both an unfortunate user input (e.g. `foo/*#42`)
    // and a remap rule whose stored `to` is a pinned pattern (reachable if wkv_t is populated manually).
    const bool pinned   = effective_pin <= CY_SUBJECT_ID_PINNED_MAX;
    const bool verbatim = name_is_verbatim(res);
    if (!verbatim && pinned) {
        return (cy_resolved_t){ .name = str_invalid, .pin = UINT16_MAX };
    }
    return (cy_resolved_t){ .name = res, .pin = effective_pin, .verbatim = verbatim };
}

// =====================================================================================================================
//                                                  MONITORING & DIAGNOSTICS
// =====================================================================================================================

#define DIAG_FOREACH(cy, diag_call, ...)                                       \
    do {                                                                       \
        CY_ASSERT((cy) != NULL);                                               \
        for (cy_diag_t* diag = (cy)->diags; diag != NULL;) {                   \
            cy_diag_t* const next = diag->next;                                \
            if ((diag->vtable != NULL) && (diag->vtable->diag_call != NULL)) { \
                diag->vtable->diag_call(diag, __VA_ARGS__);                    \
            }                                                                  \
            diag = next;                                                       \
        }                                                                      \
    } while (0)

static void diag_async_error(cy_t* const cy, cy_topic_t* const topic, const cy_err_t error, const uint16_t line_number)
{
    CY_TRACE(cy,
             "❌💥⚠️ %s error=%jd at cy.c:%ju",
             (topic != NULL) ? topic_repr(topic).str : "<no-topic>",
             (intmax_t)error,
             (uintmax_t)line_number);
    DIAG_FOREACH(cy, async_error, topic, error, line_number);
}

static void diag_topic_created(cy_topic_t* const topic) { DIAG_FOREACH(topic->cy, topic_created, topic); }
static void diag_topic_destroyed(cy_topic_t* const topic) { DIAG_FOREACH(topic->cy, topic_destroyed, topic); }

static void diag_topic_reallocated(cy_topic_t* const topic)
{
    DIAG_FOREACH(topic->cy, topic_reallocated, topic, topic_subject_id(topic), topic->evictions);
}

static void diag_gossip_processed(cy_t* const cy, cy_topic_t* const topic, const cy_str_t name, const uint64_t hash)
{
    DIAG_FOREACH(cy, gossip_processed, topic, name, hash);
}

void cy_diag_add(cy_t* const cy, cy_diag_t* const diag)
{
    if ((cy == NULL) || (diag == NULL)) {
        return;
    }
    for (const cy_diag_t* p = cy->diags; p != NULL; p = p->next) {
        if (p == diag) {
            return;
        }
    }
    diag->next = cy->diags;
    cy->diags  = diag;
}

void cy_diag_remove(cy_t* const cy, cy_diag_t* const diag)
{
    if ((cy == NULL) || (diag == NULL)) {
        return;
    }
    cy_diag_t** p = &cy->diags;
    while (*p != NULL) {
        if (*p == diag) {
            *p         = diag->next;
            diag->next = NULL;
            return;
        }
        p = &(*p)->next;
    }
}
