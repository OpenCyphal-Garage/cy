#include <cy.c> // NOLINT(bugprone-suspicious-include)
#include <unity.h>
#include "guarded_heap.h"
#include <string.h>

typedef struct
{
    cy_platform_t        platform;
    cy_platform_vtable_t vtable;
    cy_t                 cy;
    guarded_heap_t       heap;
    uint64_t             prng;
    uint32_t             oom_one_in; ///< Every allocation fails with this probability; zero to disable.
} fixture_t;

static uint64_t rnd(fixture_t* const self, const uint64_t limit) // [0, limit)
{
    self->prng += UINT64_C(0xA0761D6478BD642F);
    return rapidhash(&self->prng, sizeof(self->prng)) % limit;
}

static void* fixture_realloc(cy_platform_t* const platform, void* const ptr, const size_t size)
{
    fixture_t* const self = (fixture_t*)platform;
    if ((size > 0U) && (self->oom_one_in > 0U) && (rnd(self, self->oom_one_in) == 0U)) {
        return NULL;
    }
    return guarded_heap_realloc(&self->heap, ptr, size);
}

static void fixture_init(fixture_t* const self, const uint64_t seed)
{
    memset(self, 0, sizeof(*self));
    guarded_heap_init(&self->heap, seed);
    self->platform.vtable = &self->vtable;
    self->vtable.realloc  = fixture_realloc;
    self->cy.platform     = &self->platform;
    self->prng            = seed;
}

static void fixture_deinit(const fixture_t* const self)
{
    TEST_ASSERT_EQUAL_size_t(0, guarded_heap_allocated_fragments(&self->heap));
    TEST_ASSERT_EQUAL_size_t(0, guarded_heap_allocated_bytes(&self->heap));
}

static rxlog_t* log_new(fixture_t* const self, rxlog_set_t* const set, const uint64_t remote_id, const uint64_t mark)
{
    const uint32_t oom = self->oom_one_in;
    self->oom_one_in   = 0U;
    session_t* const s = (session_t*)mem_alloc_zero(&self->cy, sizeof(session_t));
    self->oom_one_in   = oom;
    s->log.remote_id   = remote_id;
    s->log.mark        = mark;
    const cy_tree_t* const ins =
      cavl2_find_or_insert(&set->logs, &remote_id, session_cavl_compare, &s->log.index, cavl2_trivial_factory);
    TEST_ASSERT_EQUAL_PTR(s, ins);
    return &s->log;
}

/// Returns false if out of memory.
static bool accept(fixture_t* const   self,
                   rxlog_set_t* const set,
                   rxlog_t* const     log,
                   const uint64_t     number,
                   const cy_us_t      dead_at)
{
    rxlog_block_t* block = rxlog_find(set, log, number);
    TEST_ASSERT_FALSE(rxlog_test(block, number));
    block = (block != NULL) ? block : rxlog_block_add(&self->cy, set, log, number);
    if (block != NULL) {
        rxlog_accept(&self->cy, set, block, number, dead_at);
        TEST_ASSERT_TRUE(rxlog_test(rxlog_find(set, log, number), number));
    }
    return block != NULL;
}

static size_t count_blocks(const rxlog_set_t* const set) { return cavl_count(set->blocks); }

// --------------------------------------------------------------------------------------------------------------------

/// Without gaps, there is only one block. The order of arrival does not matter.
static void test_rxlog_complete_blocks_are_merged(void)
{
    enum
    {
        number_count = 1280 // Ten blocks.
    };
    static const uint64_t origins[] = { 0U, 1U, 12345U, UINT64_MAX - (number_count / 2U), UINT64_MAX - 5U };
    for (size_t k = 0U; k < (sizeof(origins) / sizeof(origins[0])); k++) {
        for (int order = 0; order < 3; order++) {
            fixture_t   fix;
            rxlog_set_t set = { 0 };
            fixture_init(&fix, 1U);
            rxlog_t* const log = log_new(&fix, &set, 1U, origins[k]);
            for (uint64_t i = 0U; i < number_count; i++) {
                const uint64_t ix =
                  (order == 0) ? i : ((order == 1) ? (number_count - 1U - i) : ((i * 7U) % number_count));
                TEST_ASSERT_TRUE(accept(&fix, &set, log, origins[k] + ix, 1000));
            }
            const bool aligned = (origins[k] % RXLOG_BLOCK_BITS) == 0U;
            TEST_ASSERT_EQUAL_size_t(aligned ? 1U : 2U, count_blocks(&set)); // The first one lacks a few numbers.
            for (uint64_t i = 0U; i < number_count; i++) {
                TEST_ASSERT_TRUE(rxlog_test(rxlog_find(&set, log, origins[k] + i), origins[k] + i));
            }
            TEST_ASSERT_FALSE(rxlog_test(rxlog_find(&set, log, origins[k] - 1U), origins[k] - 1U));
            TEST_ASSERT_FALSE(rxlog_test(rxlog_find(&set, log, origins[k] + number_count), origins[k] + number_count));
            rxlog_destroy_all(&fix.cy, &set);
            TEST_ASSERT_TRUE(rxlog_is_empty(&set));
            fixture_deinit(&fix);
        }
    }
}

/// Without gaps, there is one allocation in total, so there is nothing that could fail later. Another log in the same
/// set must not be affected. A gap takes another block, after which the memory is not needed again.
static void test_rxlog_no_allocations_without_gaps(void)
{
    static const uint64_t origins[] = { 0U, 1280U, UINT64_MAX - 1279U, UINT64_MAX - 639U };
    for (size_t k = 0U; k < (sizeof(origins) / sizeof(origins[0])); k++) {
        fixture_t   fix;
        rxlog_set_t set = { 0 };
        fixture_init(&fix, 5U);
        rxlog_t* const other = log_new(&fix, &set, 0U, 0U);
        rxlog_t* const log   = log_new(&fix, &set, 1U, origins[k]);
        TEST_ASSERT_TRUE(accept(&fix, &set, other, 1000U, 1000));
        TEST_ASSERT_TRUE(accept(&fix, &set, log, origins[k], 1000));
        fix.oom_one_in = 1U;
        for (uint64_t i = 1U; i < 1280U; i++) {
            TEST_ASSERT_TRUE(accept(&fix, &set, log, origins[k] + i, 1000 + (cy_us_t)i));
            TEST_ASSERT_EQUAL_size_t(2U, count_blocks(&set));
        }
        TEST_ASSERT_FALSE(accept(&fix, &set, log, origins[k] + 1408U, 5000)); // Not adjacent.
        TEST_ASSERT_FALSE(accept(&fix, &set, other, 1024U, 5000));            // The previous one is not complete.
        fix.oom_one_in = 0U;
        TEST_ASSERT_TRUE(accept(&fix, &set, log, origins[k] + 1408U, 5000));
        fix.oom_one_in = 1U;
        TEST_ASSERT_EQUAL_size_t(3U, count_blocks(&set));
        for (uint64_t i = 1280U; i < 1408U; i++) {
            TEST_ASSERT_TRUE(accept(&fix, &set, log, origins[k] + i, 1000));
        }
        TEST_ASSERT_EQUAL_size_t(2U, count_blocks(&set));
        for (uint64_t i = 0U; i < 1420U; i++) {
            const uint64_t n = origins[k] + i;
            TEST_ASSERT_EQUAL(i <= 1408U, rxlog_test(rxlog_find(&set, log, n), n));
        }
        TEST_ASSERT_TRUE(rxlog_test(rxlog_find(&set, other, 1000U), 1000U));
        rxlog_destroy_all(&fix.cy, &set);
        fixture_deinit(&fix);
    }
}

/// The merged block must live as long as its longest-lived part, no matter which of them is completed last.
static void test_rxlog_merged_block_keeps_latest_expiration(void)
{
    for (int longest = 0; longest < 3; longest++) {
        for (int last = 0; last < 3; last++) {
            fixture_t   fix;
            rxlog_set_t set = { 0 };
            fixture_init(&fix, 2U);
            rxlog_t* const log = log_new(&fix, &set, 1U, 0U);
            for (int pass = 0; pass < 2; pass++) { // Everything except the last block is completed in the first pass.
                for (int b = 0; b < 3; b++) {
                    for (uint64_t i = 0U; ((b == last) == (pass == 1)) && (i < RXLOG_BLOCK_BITS); i++) {
                        const cy_us_t dead_at = ((b == longest) && (i == 50U)) ? 5000 : 1000;
                        TEST_ASSERT_TRUE(accept(&fix, &set, log, ((uint64_t)b * RXLOG_BLOCK_BITS) + i, dead_at));
                    }
                }
            }
            TEST_ASSERT_EQUAL_size_t(1U, count_blocks(&set));
            const rxlog_block_t* const block = (rxlog_block_t*)set.blocks;
            TEST_ASSERT_EQUAL_size_t(2U, block->run);
            TEST_ASSERT_EQUAL_UINT64(256U, block->first);
            TEST_ASSERT_EQUAL_INT64(5000, block->dead_at);
            TEST_ASSERT_EQUAL_INT64(5000, log->dead_at);
            rxlog_clean_blocks(&fix.cy, &set, 5000);
            TEST_ASSERT_EQUAL_size_t(1U, count_blocks(&set));
            rxlog_clean_blocks(&fix.cy, &set, 5001);
            TEST_ASSERT_EQUAL_size_t(0U, count_blocks(&set));
            TEST_ASSERT_NOT_NULL(set.logs); // The mark is still needed.
            TEST_ASSERT_EQUAL_PTR(log, rxlog_next_expired(&set, 5001));
            rxlog_destroy_all(&fix.cy, &set);
            fixture_deinit(&fix);
        }
    }
}

/// The cost of each call is bounded regardless of how much there is to release, and nothing is missed.
static void test_rxlog_cleanup_is_iterative(void)
{
    enum
    {
        log_count   = 5,
        block_count = 200
    };
    fixture_t   fix;
    rxlog_set_t set = { 0 };
    fixture_init(&fix, 3U);
    rxlog_t* logs[log_count] = { 0 };
    for (uint64_t i = 0U; i < log_count; i++) {
        logs[i] = log_new(&fix, &set, i, 0U);
        for (uint64_t b = 0U; b < block_count; b++) { // Every other one is long-lived.
            TEST_ASSERT_TRUE(accept(&fix, &set, logs[i], b * 1000U, ((b % 2U) == 0U) ? 1000 : 1000000));
        }
    }
    const size_t fragments = guarded_heap_allocated_fragments(&fix.heap);
    TEST_ASSERT_EQUAL_size_t((size_t)log_count * (1U + block_count), fragments);

    // The mark jumps ahead over all blocks of one log except one; another log is discarded.
    logs[0]->mark = 199000U;
    rxlog_discard(&fix.cy, &set, logs[1]);
    TEST_ASSERT_EQUAL_size_t(fragments, guarded_heap_allocated_fragments(&fix.heap)); // Nothing is released at once.
    size_t calls = 0U;
    for (size_t now = fragments; calls < ((log_count * block_count) / RXLOG_CLEANUP_VISITS); calls++) {
        rxlog_clean_blocks(&fix.cy, &set, 2000);
        const size_t next = guarded_heap_allocated_fragments(&fix.heap);
        TEST_ASSERT_TRUE((now - next) <= (RXLOG_CLEANUP_VISITS + 1U)); // Plus the discarded log itself.
        now = next;
    }
    TEST_ASSERT_EQUAL_size_t(1U + ((log_count - 2U) * (block_count / 2U)), count_blocks(&set));
    TEST_ASSERT_EQUAL_size_t(1U + ((log_count - 2U) * (block_count / 2U)) + (log_count - 1U),
                             guarded_heap_allocated_fragments(&fix.heap));
    for (size_t i = 0U; i < log_count; i++) {
        for (uint64_t b = 0U; (i != 1U) && (b < block_count); b++) {
            const bool expect = (i == 0U) ? (b == (block_count - 1U)) : ((b % 2U) == 1U);
            TEST_ASSERT_EQUAL(expect, rxlog_test(rxlog_find(&set, logs[i], b * 1000U), b * 1000U));
        }
    }
    rxlog_destroy_all(&fix.cy, &set);
    fixture_deinit(&fix);
}

// --------------------------------------------------------------------------------------------------------------------

enum
{
    model_logs    = 3,
    model_numbers = 4096
};

/// What must be remembered. Zero expiration time means that the number is not accepted.
typedef struct
{
    rxlog_t* log;
    uint64_t origin;
    uint64_t mark; ///< Relative to the origin.
    cy_us_t  dead_at[model_numbers];
} model_log_t;

/// Whatever is accepted and still needed must be found, and whatever has never been accepted must not be found.
static void model_check(const rxlog_set_t* const set, const model_log_t* const logs, const cy_us_t now)
{
    for (size_t i = 0U; i < model_logs; i++) {
        if (logs[i].log != NULL) {
            for (uint64_t k = 0U; k < model_numbers; k++) {
                const uint64_t number = logs[i].origin + k;
                const bool     found  = rxlog_test(rxlog_find(set, logs[i].log, number), number);
                const cy_us_t  dead   = logs[i].dead_at[k];
                TEST_ASSERT_TRUE(!found || (dead > 0));
                TEST_ASSERT_TRUE(found || (dead < now) || (k < logs[i].mark));
            }
        }
    }
    // The blocks must be ordered and must not overlap. A complete one is merged into the next one, if there is one.
    const rxlog_block_t* previous = NULL;
    for (cy_tree_t* p = cavl2_min(set->blocks); p != NULL; p = cavl2_next_greater(p)) {
        const rxlog_block_t* const block = (rxlog_block_t*)p;
        TEST_ASSERT_EQUAL_UINT64(0U, block->first % RXLOG_BLOCK_BITS);
        TEST_ASSERT_TRUE((block->bitmap[0] | block->bitmap[1]) != 0U);
        TEST_ASSERT_TRUE((block->log->dead_at == BIG_BANG) || (block->log->dead_at >= block->dead_at));
        if ((previous != NULL) && (previous->log == block->log)) {
            const uint64_t distance = (block->first - previous->first) / RXLOG_BLOCK_BITS;
            TEST_ASSERT_TRUE((distance > block->run) && (distance < model_numbers));
            const bool complete = (previous->bitmap[0] & previous->bitmap[1]) == UINT64_MAX;
            TEST_ASSERT_TRUE(!complete || (distance > (block->run + 1U)));
        }
        previous = block;
    }
}

/// Random operations on several logs that share the same set are compared against a trivial model.
static void test_rxlog_model(void)
{
    static model_log_t logs[model_logs];
    for (uint64_t seed = 1U; seed <= 60U; seed++) {
        fixture_t   fix;
        rxlog_set_t set = { 0 };
        fixture_init(&fix, seed);
        fix.oom_one_in = ((seed % 3U) == 0U) ? 4U : 0U;
        memset(logs, 0, sizeof(logs));
        cy_us_t       now      = 1;
        size_t        refused  = 0U;
        const cy_us_t lifetime = (cy_us_t)(1U + rnd(&fix, 3000U));
        for (size_t step = 0U; step < 12000U; step++) {
            now += (cy_us_t)rnd(&fix, 2U);
            const size_t       ix  = (size_t)rnd(&fix, model_logs);
            model_log_t* const log = &logs[ix];
            if (log->log == NULL) {
                memset(log, 0, sizeof(*log));
                log->origin = (rnd(&fix, 2U) == 0U) ? (0U - rnd(&fix, model_numbers)) : rnd(&fix, UINT64_MAX);
                log->log    = log_new(&fix, &set, ix, log->origin);
            }
            const uint64_t       k     = rnd(&fix, rnd(&fix, model_numbers) + 1U); // Prefer the lower ones.
            const uint64_t       n     = log->origin + k;
            rxlog_block_t* const block = rxlog_find(&set, log->log, n);
            const cy_us_t        dead  = now + (cy_us_t)rnd(&fix, (uint64_t)lifetime);
            switch (rnd(&fix, 400U)) {
                case 0U: // Another session.
                    rxlog_discard(&fix.cy, &set, log->log);
                    log->log = NULL;
                    break;
                case 1U: // The mark moves ahead.
                    log->mark      = (log->mark > (k / 2U)) ? log->mark : (k / 2U);
                    log->log->mark = log->origin + log->mark;
                    break;
                case 2U: // Many at once.
                    for (uint64_t i = k; (i < model_numbers) && (i < (k + 1000U)); i++) {
                        const uint64_t m = log->origin + i;
                        if (!rxlog_test(rxlog_find(&set, log->log, m), m) && accept(&fix, &set, log->log, m, dead)) {
                            log->dead_at[i] = dead;
                        }
                    }
                    break;
                default:
                    if (rxlog_test(block, n)) {
                        rxlog_block_prolong(block, dead);
                        log->dead_at[k] = later(log->dead_at[k], dead);
                    } else if (((step % 4U) == 0U) && (block != NULL)) { // Best-effort, may only fill the gaps.
                        rxlog_accept(&fix.cy, &set, block, n, BIG_BANG);
                        log->dead_at[k] = 1; // There is no guarantee that it is remembered.
                    } else if (accept(&fix, &set, log->log, n, dead)) {
                        log->dead_at[k] = dead;
                    } else {
                        refused++;
                    }
                    break;
            }
            rxlog_clean_blocks(&fix.cy, &set, now);
            TEST_ASSERT_NULL(rxlog_next_expired(&set, BIG_BANG)); // Only moves the cursor.
            if ((step % 200U) == 0U) {
                model_check(&set, logs, now);
            }
        }
        TEST_ASSERT_EQUAL((seed % 3U) == 0U, refused > 0U);
        for (size_t i = 0U; set.blocks != NULL; i++) { // Eventually, everything expires, incl. the logs.
            rxlog_clean_blocks(&fix.cy, &set, now + lifetime);
            TEST_ASSERT_TRUE(i < ((model_logs * model_numbers) / RXLOG_BLOCK_BITS));
        }
        for (size_t i = 0U; (i < model_logs) && (set.logs != NULL); i++) {
            rxlog_t* const log = rxlog_next_expired(&set, now + lifetime);
            if (log != NULL) {
                rxlog_discard(&fix.cy, &set, log);
            }
        }
        TEST_ASSERT_TRUE(rxlog_is_empty(&set));
        fixture_deinit(&fix);
    }
}

// --------------------------------------------------------------------------------------------------------------------

/// All messages of a session must match no matter in which order they arrive, and the range must always contain its
/// first tag. Another session does not match.
static void test_session_match(void)
{
    fixture_t fix;
    fixture_init(&fix, 4U);
    for (size_t i = 0U; i < 20000U; i++) {
        const uint64_t first = ((i % 2U) == 0U) ? (0U - rnd(&fix, 100000U)) : rnd(&fix, UINT64_MAX);
        const uint64_t limit = UINT64_C(1) << rnd(&fix, LOG_SEQNO_MAX);
        session_t      self  = { .first_min = first - (UINT64_C(1) << 62U), .first_max = first + (UINT64_C(1) << 62U) };
        for (size_t k = 0U; k < 20U; k++) {
            const uint64_t seqno = rnd(&fix, limit);
            uint64_t       least = 1U;
            while ((least * 2U) <= (seqno + 1U)) {
                least *= 2U;
            }
            least--;
            const uint64_t tag = first + seqno;
            TEST_ASSERT_TRUE(session_match(&self, tag - (2U * least), tag - least));
            TEST_ASSERT_FALSE(is_before(first, self.first_min));
            TEST_ASSERT_FALSE(is_before(self.first_max, first));
            TEST_ASSERT_TRUE((self.first_max - self.first_min) <= least);
        }
        const session_t old   = self;
        const uint64_t  other = first + (UINT64_C(1) << 60U) + rnd(&fix, UINT64_C(7) << 61U);
        TEST_ASSERT_FALSE(session_match(&self, other - rnd(&fix, limit), other));
        TEST_ASSERT_EQUAL_UINT64(old.first_min, self.first_min);
        TEST_ASSERT_EQUAL_UINT64(old.first_max, self.first_max);
        // The comparison is ambiguous halfway around the circle.
        for (uint64_t k = 0U; k < 7U; k++) {
            const uint64_t opposite = first + (UINT64_C(1) << 63U) + k - 3U;
            TEST_ASSERT_FALSE(session_match(&self, opposite - rnd(&fix, limit), opposite));
            TEST_ASSERT_FALSE(session_match(&self, opposite, opposite));
            TEST_ASSERT_FALSE(session_match(&self, opposite, opposite + rnd(&fix, limit)));
        }
        // The bounds are exact at the ends of the range of each logarithm.
        const uint64_t span = (UINT64_C(1) << rnd(&fix, LOG_SEQNO_MAX)) - 1U;
        TEST_ASSERT_TRUE(session_match(&self, (first + span) - (2U * span), first));
        TEST_ASSERT_EQUAL_UINT64(first, self.first_max);
        TEST_ASSERT_TRUE(session_match(&self, first, (first + (2U * span)) - span));
        TEST_ASSERT_EQUAL_UINT64(first, self.first_min);
        // Even the adjacent tag does not match now.
        TEST_ASSERT_FALSE(session_match(&self, first + 1U, first + 1U));
        TEST_ASSERT_FALSE(session_match(&self, first - 1U, first - 1U));
        TEST_ASSERT_TRUE(session_match(&self, first, first));
    }
    fixture_deinit(&fix);
}

void setUp(void) {}
void tearDown(void) {}

int main(void)
{
    UNITY_BEGIN();
    RUN_TEST(test_rxlog_complete_blocks_are_merged);
    RUN_TEST(test_rxlog_no_allocations_without_gaps);
    RUN_TEST(test_rxlog_merged_block_keeps_latest_expiration);
    RUN_TEST(test_rxlog_cleanup_is_iterative);
    RUN_TEST(test_rxlog_model);
    RUN_TEST(test_session_match);
    return UNITY_END();
}
