# Cyphal v1.1 design notes

These notes are useful for understanding how the protocol is built but may not be useful for end-users.

The Cyphal session layer is a new addition in Cyphal v1.1. It provides higher-level protocol abstractions including named topics, new RPC semantics, optional reliable and ordered message delivery, and service discovery. The objective is to provide intentionally compact and highly robust publish-subscribe and request-response communication patterns that can be used in a variety of applications, including those with stringent real-time and reliability requirements. The solution is fully decentralized and is based on a simple CRDT consensus algorithm internally.

The Cyphal transport layer is borrowed from Cyphal v1.0 with only minimal changes; crucially, the transport layer has seen no increase in complexity compared to the previous version, and Cyphal/CAN v1.0 remains compatible and interoperable with the new Cyphal v1.1.

## Transport layer requirements

The transport layer provides _unreliable_ _deduplicated_ (at most one) _unordered_ delivery of messages either to:

- A specified _remote node_ (unicast).
- A _group of subscribers_ on a given _subject_ identified with a numerical subject-ID (IGMP group, CAN ID, etc).

An exception is applied to the single _broadcast subject_ that takes the highest subject-ID, and to the subjects of the gossip shards: deduplication is not required on them to improve scalability; the session layer accepts occasional message duplication there. This exception is due to the fact that all nodes participate in the broadcast subject, which may put strain on the smaller nodes.

The transport layer supports messages of arbitrary size, providing _segmentation_/_reassembly_ transparently to the higher layers. In high-reliability applications, redundant transport interfaces with transparent failover may be used.

The transport layer guarantees message integrity; messages are either delivered intact or not delivered.

The transport layer _does not_ provide message ordering recovery or reliable delivery (messages may arrive out of order or may not arrive at all).

Each message is given to the transport layer with a transmission deadline. Once it is over, the message should be dropped instead of being sent late, e.g., after an interface was disconnected for a while. The session layer depends on this to recognize duplicates, as it has to assume some longest transit time; see [Retransmissions](#retransmissions).

The transport layer provides network participant discovery as a side effect of joining the broadcast subject.

These are very basic functions that result in a very compact transport interface contract that is easy to implement. The Cyphal specification predefines some transport layers, such as Cyphal/UDP or Cyphal/CAN; additional transport layers can be easily constructed ad-hoc as well.

## Session layer

For the description of the CRDT consensus algorithm and the topic allocation protocol, please refer to the formal specifications in `/model`.

The transport delivers deduplicated messages, but duplication due to retransmission in case of lost acks may still occur (for the transport such messages are seen as distinct). To mitigate, additional deduplication is performed at the session layer only for reliable messages based on their 64-bit unique tags.

The session layer is designed to be mostly invariant to the delivery method used: multicast, unicast, or broadcast. This allows senders to choose the preferred delivery method ad-hoc. Therefore, the maximum message size accepted via unicast must be no less than via multicast.

The reliable delivery logic is built on the assumption that any given message may be sent either in reliable mode (requiring recipients to acknowledge) or in best-effort mode. Once a message is sent in either mode, it may no longer be transmitted again in a different mode. This assumption is valid for any practical application and slightly simplifies the construction of the reliable delivery machinery. Indeed, the library itself does not even provide an interface that would allow the application to transmit a message again using a different mode: once a message is sent, the tag is incremented, meaning that any subsequent transmissions will be seen by the network as separate messages, thus ensuring that the application cannot violate the assumption.

### Design principles

These principles are behind most of the decisions below. Solutions that disregard them have been considered and rejected.

- **Nodes assume as little as possible about each other.** They may run different software with different settings, e.g., timeouts and memory limits. If a node depends on something that only the other one knows, then the other one has to say so. Consequently, a node does not try to anticipate the restrictions of others either.
- **No guessing by means of thresholds and timeouts.** A threshold is wrong for some applications no matter what the value is, and a longer timeout only makes the same problem appear later. Where chance is involved, an undesirable outcome must be practically impossible; the benchmark is a probability well below $10^{-13}$ per event.
- **Guarantees are limited to the lifetimes of their participants.** What a subscriber is guaranteed begins when it is created and ends when it is destroyed, and likewise for publishers, requests, and nodes. For example, a message that was delivered before a restart of the node may be delivered again; this is not a duplicate. Likewise, a subscriber is not guaranteed to receive what was published before it was created.
- **One guarantee must not defeat another.** In particular, a message must not be dropped merely because it could be a duplicate, as retransmissions exist for a reason.
- **Uncertainty about duplicates is not passed on to the application.** The application cannot resolve it, and this would mix the delivery of messages with its logic.
- **Logarithmic complexity at most in whatever the network controls,** such as the number of remotes or topics. Linear complexity is only acceptable in what the local application controls. Exceptions need a good reason; e.g., a reliable publication has to keep track of every known subscriber, each of which replies anyway.
- **Memory matters as much as complexity.** A state is only created once there is something to remember, and it is released as soon as possible.
- **The headers are small and have a fixed size.** Those of messages always include the gossip, so there is only room for coarse values of anything else.
- **The application is trusted to choose sensible parameters.** The library does not impose limits of its own to prevent a bad configuration.
- **The session layer is not aware of specific transports.** Any peculiarities, such as compatibility with other protocols, are up to the transport layer, which has to present them like everything else, including headers with consistent tags.
- **Simplicity takes precedence over contrived scenarios.** These are listed in `LIMITS.md` instead.

### Subject-ID ranges

The set of subject-ID values ranges from zero (inclusive) up to some transport-specific boundary. For Cyphal/CAN, the maximum is $2^{16}-1$, while for Cyphal/UDP (and all IPv4-based transports in general) the maximum is $2^{23}-1$ due to L2 multicast limitations.

Subject-ID values from 0 to 8191 inclusive are reserved for pinned topics.

The maximum subject-ID value is reserved for broadcast subject that is used for low-rate broadcast gossip propagation and scouts. For Cyphal/CAN, this is subject 65535=0xffff, for Cyphal/UDP this is 8388607=0x7fffff.

Values from 8192 (inclusive) up to (8191+modulus) (inclusive) are used for automatic subject-ID allocation for topics. The top subject-ID is reserved for the broadcast subject. The subject-IDs below it and above the automatic allocation range are reserved for sharded per-topic gossips. The shard count must be in [1, modulus). The modulus is the largest prime number not greater than $(2^N-1)-8192-\text{gossip\textunderscore{}shards}$, where $N$ is the subject-ID bit width, such that $\text{modulus} \mod 4 = 3$ holds. This yields the required constants 57203, 8378431, and 4294954663 for 16-, 23-, and 32-bit subject-ID spaces respectively. Independent implementations must use these values to interoperate. The modulo-4 condition enables very efficient constant-time reconstruction of the eviction counter from the subject-ID; while this capability is currently not used in the protocol design (an attempt to use it to optimize gossip propagation was made but rejected due to ambiguities that arise once the eviction counter exceeds half the modulus), it might come useful in the future, especially for diagnostic tools. For posterity, a simple solver that reconstructs the eviction counter from the subject-ID is provided below.

The subject-ID is derived from the topic hash and eviction counter using quadratic probing. This probing strategy guarantees unique placement until the eviction counter exceeds half the modulus, at which point the sequence will restart. Such restarting behavior is expected and may occur during normal operation of the network.

The eviction counter itself is used as a Lamport clock and is not expected to overflow, as it is wide enough; for reference, it will take 136 years of continuous churn at 1 Hz to overflow a 32-bit eviction counter (eviction counters are not incremented continuously but only when the network configuration is changed in a way that triggers collisions, so the limit is unreachable in any practical scenario). Formal models assume that eviction counters never exceed $2^{32}-1$.

```c++
// a**e mod m
static uint32_t pow_mod_u32(uint32_t a, uint32_t e, const uint32_t m)
{
    uint32_t r = 1 % m;
    a %= m;
    while (e) {
        if (e & 1U) {
            r = (uint32_t)(((uint64_t)r * (uint64_t)a) % m);
        }
        a = (uint32_t)(((uint64_t)a * (uint64_t)a) % m);
        e >>= 1U;
    }
    return r;
}

// Legendre symbol: a^((p-1)/2) mod p is 1 for residues, p-1 for non-residues, 0 for a==0.
static bool is_quadratic_residue_prime(const uint32_t a, const uint32_t p)
{
    return (a == 0) || (pow_mod_u32(a, (p - 1U) / 2U, p) == 1U);
}

// Derives evictions from a non-pinned subject-ID. For pinned subject-ID returns zero unconditionally.
// Assumes subject_id_modulus is a prime with (subject_id_modulus % 4) == 3.
// Returns UINT32_MAX if the subject-ID was obtained using distinct parameters/expression (no solutions).
// If evictions>floor(modulus/2), the subject-ID sequence repeats, leading to non-unique solutions.
// Complexity is O(1).
// This implementation follows from Euler's criterion; moduli 57203 and 8378431 have also been brute-force verified.
static uint32_t topic_evictions_from_subject_id(const uint64_t hash,
                                                const uint32_t subject_id,
                                                const uint32_t subject_id_modulus)
{
    const uint32_t p = subject_id_modulus;
    assert((p > 3) && ((p & 3U) == 3U)); // Method below requires p&3=3, i.e. p%4=3
    if (subject_id <= CY_SUBJECT_ID_PINNED_MAX) {
        return 0; // Pinned subject; eviction count is not meaningful here.
    }

    const uint32_t base = subject_id - (CY_SUBJECT_ID_PINNED_MAX + 1U);
    if (base >= p) {
        return UINT32_MAX; // The subject-ID was calculated using distinct parameters.
    }

    const uint32_t delta = (uint32_t)(((uint64_t)base + (uint64_t)p - (hash % p)) % p); // delta = (base - h) mod p
    if (!is_quadratic_residue_prime(delta, p)) {
        return UINT32_MAX; // The subject-ID was calculated using distinct parameters.
    }

    // sqrt(delta) mod p (since p % 4 == 3): r = delta^((p+1)/4) mod p
    const uint32_t r1 = (delta == 0U) ? 0U : pow_mod_u32(delta, (p + 1U) / 4U, p);
    const uint32_t r2 = (r1 == 0U) ? 0U : (p - r1);

    uint32_t       best     = UINT32_MAX;
    const uint32_t roots[2] = { r1, r2 };
    for (unsigned i = 0; i < 2; i++) {
        const uint64_t s = roots[i];
        // We assume the eviction counter doesn't exceed half-modulus as that leads to ambiguity.
        if ((s <= (p / 2U)) && (s < best)) {
            assert(base == ((hash % p) + ((uint64_t)(s % p) * (uint64_t)(s % p)) % p) % p);
            best = (uint32_t)s;
        }
    }
    return best;
}
```

### Headers

The transport layer just ferries opaque blobs between nodes. The job of the session layer is to build and interpret them. To enable that, the session layer adds small fixed-size headers to messages. All headers carry the header type in the first byte; the rest is header-specific. All headers have a fixed size of 24 bytes and favor natural alignment where possible to simplify parsing. The following header types are defined:

```c++
#define HEADER_BYTES     24U
typedef enum
{
    header_msg_be   = 0,    ///< Best-effort published message with user payload.
    header_msg_rel  = 1,    ///< Reliable published message with user payload. Requires acknowledgement.
    header_msg_ack  = 2,    ///< Acknowledgement of a reliable published message. No payload.
    header_msg_nack = 3,    ///< Negative acknowledgement of a reliable published message. No payload.
    header_rsp_be   = 4,    ///< Best-effort response with user payload. Requires no acknowledgement.
    header_rsp_rel  = 5,    ///< Reliable response with user payload. Requires acknowledgement.
    header_rsp_ack  = 6,    ///< Acknowledgement of a reliable response. No payload.
    header_rsp_nack = 7,    ///< Negative acknowledgement of a reliable response. No payload.
    header_gossip   = 8,    ///< Topic allocation CRDT gossip. No payload.
    header_scout    = 9,    ///< Discovery scout. No payload.
    // Rest reserved for future use.
} header_type_t;
```

DSDL notation is used to define the headers. Void fields are sent zero and ignored on reception. Incompatibility fields are sent zero; on reception, messages must be discarded if nonzero.

#### Types 0 (best-effort message publication), 1 (reliable message publication)

Each message carries its own _inline_ CRDT gossip state, which allows instant consensus update without waiting for the next normal gossip. Such inline gossips are not essential for protocol correctness (CRDT convergence), but it does improve its performance.

The message tags must be unique across reboots to avoid misattribution; for that, they are randomly initialized and incremented with every published message to enable ordering reconstruction and loss detection. Message tags can be initialized using PRNG with a good seed; the API docs provide examples how this could be achieved (easily) on an embedded system without a hardware TRNG. It follows that tags wrap around.

The counter is created together with the topic on the publishing node and is shared by all publishers of this node on the topic. This is the beginning of a _session_, which ends when the topic is removed or the node restarts. The _seqno_ of a message is the number of messages that the node has published on the topic before it, i.e., the difference between the tag of the message and the initial tag. The remotes do not know the initial tag, so each message carries the logarithm of its seqno, which tells them approximately how many messages precede it; it is zero only in the very first message. The value is the same in all retransmissions of the message.

`log_timeout` tells for how long the publisher may still transmit what it has published so far, so that the subscribers know for how long they have to remember what they have accepted. It is computed anew for every transmission, and it covers all messages that the node has published on the topic, regardless of their outcome, instead of only the one that carries it, because the subscribers also have to know when no older message can arrive anymore. This includes best-effort messages, which are not retransmitted but may wait in the transmission queue until their deadline. The remaining time is less than $2^{\text{log\textunderscore{}timeout}+1}$ seconds, unless the value is saturated. It is a duration rather than a point in time because the clocks of the nodes are not synchronized.

`log_backlog` tells the distance to the oldest pending reliable message on the topic, so that the subscribers can forget everything before it early; any older reliable message that arrives nonetheless is refused. The distance is the difference between the tags of this message and that one, or zero if there is none. It is less than $2^{2 \times \text{log\textunderscore{}backlog}+8}$, unless it is capped; the scale is coarse because the subscribers are expected to release memory in blocks, and because messages that are merely delayed a little by the network must not be refused.

Both are needed: `log_backlog` lets the subscribers release memory while the publisher is active, and `log_timeout` does so after it has become silent. A single bit that tells if anything is pending would not be enough because there is always something pending on a busy topic.

All of these values are rounded, so the subscribers have to assume the worst case, i.e., the longest time and the largest distance. The largest values have no special meaning, so whatever exceeds them is not covered; see `LIMITS.md`.

```bash
uint8  type
uint6  log_seqno        # floor(log2(seqno+1)). log_seqno>48 is unreachable and reserved for future use; discard.
uint4  log_timeout      # floor(log2(remaining time in seconds, rounded up, at least 1)), saturated.
uint3  log_backlog      # min(7, max(0, floor(log2(distance))-6)/2) with integer division; 0 if the distance is 0.
void3
int8   topic_log_age    # floor(log2(topic_age)) if topic_age>0 else -1.
uint32 topic_evictions  # For pinned topics, this is 0xFFFFFFFF-subject_id.
uint64 topic_hash       # For subject allocation collision detection and immediate consensus updates.
uint64 tag              # For ordering recovery and acknowledgement & response correlation. Random-init, wraparound.
# Payload follows.
```

#### Types 2 (publication acknowledgement), 3 (publication negative acknowledgement)

Sent in response to a reliable message publication. The priority level must match that of the original message.

Acknowledgements are sent in response to successfully receiving a reliable message such that it is either passed to the application, or scheduled to be passed soon.

A negative acknowledgement is sent if a reliable message is unicast to a node that knows the topic but has no subscribers on it, i.e., after they are destroyed, unless the message was accepted before that. This informs the publisher that the node is no longer interested, such that it can cease the delivery attempts early instead of waiting for the deadline.

There is no reply if the topic is not known, because it might be about to be discovered by a pattern subscriber, so the next attempt may be successful. There is no reply either if a subscriber exists but does not accept the message for any reason, such as lack of memory or an ordering violation, because a negative acknowledgement would tell the publisher that the node is no longer interested in the topic.

Multicast messages do not use negative acknowledgements because once a subscriber is destroyed, subject membership is ceased, so further messages from that topic will be unlikely to arrive.

```bash
uint8  type
void24
uint32 incompatibility
uint64 topic_hash       # From the acknowledged message.
uint64 tag              # From the acknowledged message.
```

#### Types 4 (best-effort response), 5 (reliable response)

Response tags are not used for ordering recovery since there is a seqno available, and there is no risk of reboot misattribution -- they are only needed for acknowledgement correlation and as such they are much narrower and there is no monotonicity requirement, the sender can choose values arbitrarily.

```bash
uint8  type
uint8  tag              # Chosen by the responder arbitrarily for ack correlation, if needed.
uint40 seqno            # Incremented starting from zero for each response to this message; used for streaming.
uint4  log_timeout      # As in messages, but only for this response; zero if best-effort.
void4
uint64 topic_hash       # Topic hash of the published message this response pertains to.
uint64 message_tag      # The tag of the published message this response pertains to.
# Payload follows.
```

#### Types 6 (response ack), 7 (response nack)

A NACK means that the request no longer exists at the client, so the server must stop streaming. If the request exists but the client does not accept the response for any reason, it does not reply at all; see [Retransmissions](#retransmissions).

The (n)ack priority level must match that of the original response.

```bash
uint8  type
uint8  tag              # Chosen by the responder arbitrarily for ack correlation, if needed.
uint40 seqno            # Incremented starting from zero for each response to this message; used for streaming.
void8
uint64 topic_hash       # Topic hash of the published message this response pertains to.
uint64 message_tag      # The tag of the published message this response pertains to.
```

#### Type 8 (topic allocation CRDT gossip)

See the `model/` directory for the design rationale.

Pinned topics request a specific subject-ID. Their eviction counter is set to `0xFFFFFFFF - subject_id`, thus reserving the range at and above 0xFFFFE000. For one topic hash, a pinned state and a non-pinned state still arbitrate as ordinary divergent CRDT states. Their high eviction values only matter on equal-log-age ties; they do not bypass age-based arbitration.

Distinct pinned topics may share the same subject-ID. They are not collision-arbitrated against each other; receivers demultiplex same-subject traffic by the per-message topic hash. Pinned topics also cannot collide with automatically allocated topics because their subject-ID ranges are disjoint.

There is another desirable consequence of this design. It is expected that the 32-bit eviction counter will never wrap around due to its slow increment rate, so the reserved range is unreachable. If, however, there was a pathological scenario where the eviction counter is incremented at a high rate long enough to risk overflow, the reserved range at the top would automatically arrest the growth at 0xFFFFE000, effectively pinning the topic at the subject-ID of 8191, resulting in a graceful degradation of the protocol instead of a catastrophic failure due to wraparound (which the consensus protocol is not designed to handle).

```bash
uint8  type
void16
int8   topic_log_age    # floor(log2(topic_age)) if topic_age>0 else -1.
uint32 incompatibility
uint64 topic_hash
uint32 topic_evictions  # For pinned topics, this is 0xFFFFFFFF-subject_id.
void24                  # May be used to extend the evictions counter and/or some other purpose.
utf8[<=CY_TOPIC_NAME_MAX] topic_name  # Has 1 byte length prefix. The name is normalized.
# Total size is 24 bytes + topic name length.
```

#### Type 9 (discovery scout)

This is typically broadcast to let every node check if it has any matching topics. On match, responses are sent as ordinary CRDT gossip messages. Implicit topics (those without a local publisher or verbatim subscriber) should not be reported, as that would keep them alive after all explicit users are gone. Responses are usually unicast, but this is not required; the only requirement is that the requester should be likely to receive them.

```bash
uint8  type
void24
uint32 incompatibility
uint64 incompatibility1
void56
utf8[<=CY_TOPIC_NAME_MAX] pattern  # Has 1 byte length prefix. The pattern is applied to normalized names.
# Total size is 24 bytes + pattern length.
```

Currently, the name has to be non-empty. Empty-name scouts are reserved for future use.

### Retransmissions

A reliable message or response is retransmitted until it is acknowledged, or until there is no time left for another attempt before the deadline. The acknowledgement may be lost as well, so the receiver has to keep a log of what it has accepted in order to recognize duplicates.

Retransmissions are also why it is acceptable that the allocation of topics takes a while to converge: a topic can be used at once, and whatever must be delivered can be sent reliably.

A receiver cannot know for how long a retransmission may still arrive. If it guesses, it either forgets too early, so the same message is delivered twice, or it has to refuse whatever it is not sure about, so messages are lost. Therefore, publishers state what their subscribers would otherwise have to guess: how many messages they have published, for how long they may still transmit them, and which ones are finished; see the headers above. With this information, nothing is forgotten before it is safe, so a message that is neither finished nor in the log is always new. A message is delivered once, or it is not acknowledged.

The interval between the attempts grows exponentially, but not beyond a limit. Without it, the last attempt could take place long before the deadline, so the message would be lost if the remote becomes reachable again later than that. The limit also bounds the delay after the remote becomes reachable again. The price is more useless traffic while it is not. An attempt is aborted when the next one is due, so the limit also bounds the time that a message may take to transmit, except for the last attempt, which can take all of the remaining time; this is why there is no single value that fits every application, and the limit can be changed per node and per publisher.

#### Log

The log is a set of numbers, such as the tags of messages. It grows on demand: a small bitmap block is allocated for each group of adjacent numbers once one of them is accepted. A group does not need a block of its own anymore if all of its numbers are accepted. Hence, as long as there are no gaps, the last block moves along with the newest number, and the log does not grow regardless of how many messages are received. After a temporary loss of connectivity, the messages that were published in the meantime and those that are published afterward arrive at the same time, so the log grows in proportion to the number of pending messages until all of them are received.

It is known when each block can be released: when its messages are finished, or when the announced time is over. Each block is kept until the latest time that was announced by the messages recorded in it, including their repeated copies, because more of them may follow. When the sender stops transmitting, there may still be copies in transit. The longest transit time is the only thing that the receiver has to assume, so it is configurable.

The memory is allocated before the message is delivered. If there is none, the message is ignored, so it will be retransmitted, and there may be enough memory by then. A lack of memory is not a normal occurrence but a fault, where the system keeps operating in a degraded mode: fewer messages are accepted, but none are delivered twice. Hence, nothing is removed from the log to make room, with one exception that is explained below.

A reliable message that is not accepted by any subscriber is not recorded, otherwise its retransmission would be acknowledged without having been delivered.

The number of remotes and the gaps in the log are controlled by the network. Therefore, the logs and their blocks are kept in search trees, and the cleanup is done in small steps, both when messages arrive and in the event loop.

#### Messages

A node keeps one state per session of a remote publisher on a topic, shared by all of its subscribers. It consists of the log, which messages are finished, what is known about the first tag of the publisher, and the time when the state expires, which is the latest of all announced times. All messages update this state in the same way, regardless of whether they are reliable or if they are accepted, because each one carries the same information about its publisher. Best-effort messages are never retransmitted, so they are always new. They leave gaps in the log between the reliable ones, but these are closed if there is a block for them already.

If a node has several local subscribers on the topic, they share one acknowledgement, because publishers do not know how many there are. It is sent if at least one of them has accepted the message. Ordered subscribers may refuse a message that others accept, usually because it has arrived too late for them, or because there is no memory to hold it. They do not get it again, because retransmissions are recognized as duplicates for all local subscribers. This does not affect other nodes, each of which has to acknowledge the message on its own.

Finished messages are refused even if they are not in the log, because it may no longer cover them, so a late copy could not be told from a new message. This does not defeat any guarantee because the publisher no longer waits for them. It is also why the state is kept for longer than the blocks of the log.

The state is only created once there is something to remember, which is when the first reliable message is accepted, unless there are ordered subscribers. Hence, topics that are only used for best-effort messages do not need any. It does not matter if reliable messages appear later: whatever preceded them was either best-effort or not accepted, so none of it can be a duplicate. If there are no more reliable messages, the blocks of the log expire.

A publisher that has restarted starts with an unrelated tag, because the tags are initialized randomly. Each message tells approximately how many others precede it, which gives a range for the first tag. Every message narrows this range down. If there is no overlap, the message belongs to another session, which needs a state of its own. No timeouts are involved, and since the tags are 64 bits wide, a restart practically cannot go unnoticed. The exact probability is as follows.

Let the first tag of each session be uniformly distributed and independent of the others. A message with the seqno $n$ and $k = \lfloor \log_2(n+1) \rfloor$ satisfies $2^k-1 \le n \le 2^{k+1}-2$, which leaves $2^k$ possible values for the first tag. The intersection of the ranges of all messages $n_1, n_2, \ldots$ that have been received since the state was created contains $W+1$ values, where

$$W = \min_i \left( n_i - (2^{k_i}-1) \right) + \min_i \left( (2^{k_i+1}-2) - n_i \right) \le n_1$$

Hence, the first tag is known exactly ($W=0$) if the very first message is received. Otherwise, $W$ is limited by how many messages were published before the state was created, e.g., because the subscriber has joined late; once the seqno passes the next power of two, $W$ is at most the number of messages that were missed right at that point.

A restart is missed if the range of the first message received from the new session, with the seqno $n'$ and $k'$ respectively, overlaps with the intersection. The probability per restart, topic, and subscribing node is:

$$P = \frac{W + 2^{k'}}{2^{64}} \le \frac{n_1 + n' + 1}{2^{64}}$$

This is $5 \times 10^{-20}$ if no messages are missed, and it meets the benchmark given above as long as fewer than 1.8 million messages in total precede the first ones received from both sessions. If a subscriber joins after a billion messages, it is at most $5 \times 10^{-11}$ until the next power of two, which is accepted. If a restart is missed, the messages of the new session are mistaken for those of the old one, so they may be refused, or at worst acknowledged without being delivered. The same applies to a message of the old session that arrives after the restart, where $n'$ is its own seqno, and $W$ is that of the new session.

Ordered subscribers depend on the same state. Each of them only adds a buffer for the messages that have arrived too early, and the last tag that it has delivered. The state is kept for longer by the reordering window because messages may be held for that long. If the publisher restarts, the messages in the buffer are delivered before those of the new session. If the range shows that nothing precedes a message, it is delivered at once; otherwise, it is held for the reordering window because it may have overtaken others. This happens if the subscriber has just joined, and again if the publisher was silent for so long that its state has expired.

Ordered subscribers refuse whatever is older than the last message that they have delivered. Hence, a retransmission can only fill a gap until the subscriber moves past it, which happens when the reordering window expires, or when many newer messages arrive because only a few are held. A longer window recovers more losses at the expense of latency, but not at high message rates.

A message that is still in transit while its publisher restarts may arrive after those of the new session. Therefore, the state of the previous session is kept until it expires, and each message is handled by the session that it belongs to. It is not known which of the two is the older one: if the subscriber has not received anything from the previous session before, its late message looks like another restart. Hence, the late messages are not ignored, and if there is a third session, the one that was discovered first is discarded. If the memory runs out, one of the two gives way to whichever needs it, otherwise a publisher that has restarted might not be heard until the state of its previous session expires.

If there are no subscribers anymore, the log is only used to acknowledge the retransmissions of the messages that were accepted earlier, because a publisher that is still waiting must not be told that they were rejected. The messages that arrive then do not affect its expiration, because the topic cannot be removed until then.

#### Publishers

Reliable delivery applies to the subscribers that the publisher knows when it publishes a message. This is fundamentally the same as in DDS, except that the publisher learns its subscribers from their acknowledgements alone, which takes much less state.

A message is complete once every subscriber that was known when it was published has replied, and at least one of them has accepted it. If none was known, then the first acknowledgement is enough. At the deadline, one acknowledgement is enough as well, because the message has been delivered to someone.

Retransmissions are sent to everyone because there may be new subscribers. Publishers may rely on node- or application-specific heuristics to decide when to resort to unicast delivery instead of multicast so as not to bother other subscribers. One simple rule implemented in Cy is to switch to unicast when only a single known subscriber is left with a pending ack. Such heuristics may differ because this does not affect wire compatibility; note though that switching to unicast early undermines the subscriber discovery mechanism.

A subscriber that misses several messages in a row, or that sends a negative acknowledgement, is forgotten until it acknowledges something again. Otherwise, every message would remain pending until its deadline because of subscribers that are gone. Counting the missed messages is similar to the _suspicion_ known from failure detectors such as SWIM: a single loss does not mean that the remote is gone for good.

The publisher does not give up on a message until the deadline because it does not know if it can still be delivered, nor how much its subscribers can remember. Giving up earlier would also make it consider the subscribers unreachable too early, such that it would stop waiting for them, which causes losses.

#### Responses

Each response is announced on its own, so there is nothing else to know about the server. Therefore, the log of responses has no sessions. Servers do not tell which responses are finished either, as they would need a state per stream to know that, so a block is only released when its announced time is over. This only takes more memory if some of the responses are never received. This is why each block expires on its own; otherwise, the log of a long stream would grow for as long as some of the responses are missing. Most requests have only one response per server, so the first responses to the requests that were sent one after another share a block.

A client replies to a reliable response as follows:

- ACK: the response is accepted, either now or earlier.
- NACK: the request no longer exists, and the response was not accepted before.
- No reply: the request exists but there is not enough memory to accept the response.

In the latter case, a NACK would end a stream that is still needed, whereas silence only causes another retry.

The log does not depend on the request. If the client leaves right after it has accepted a response and the acknowledgement is lost, the next copy is acknowledged as well, so the server is not misled. For anything else, be it a new response or a retry, the client sends a NACK, so the server finds out immediately that it can stop.

#### Rejected alternatives

- **A log that forgets its oldest entries to make room for new ones.** What has been removed cannot be told from what has never arrived, so messages are either lost or delivered twice, depending on how many newer ones there are. After a loss of connectivity, this affects most of the pending messages. If the log has to be bounded, e.g., on safety-critical nodes, then reaching the limit is the same kind of fault as the lack of memory, so new messages have to be refused.
- **A fixed lifetime of the log, or a small record of the discarded ones that is kept for longer.** Any time that does not follow from what the publisher has announced is too short for some deadlines.
- **Ranges of accepted numbers instead of bitmaps.** After a loss of connectivity, the pending messages arrive in a random order, so there would be almost as many ranges as messages.
- **A flag that tells retransmissions from first transmissions.** It does not tell if the message has been received before, as the first transmission may have been lost.
- **Delivery policies** that let the subscriber choose between _at most once_ and _at least once_, and a mark for potential duplicates. The former drops messages that are not duplicates, e.g., the first ones on a new topic, so there is no point in reliable delivery. The latter burdens the application: if it ignores a marked message, then the publisher has been told that the message is delivered although it is not. This does not concern subscribers that tolerate duplicates and could do without the log.
- **Recognizing a restart of the publisher by the distance between the tags.** An old retransmission looks the same. A threshold limits either the message rate or the deadline.
- **Session identifiers.** There is only room for a few bits in the header, so a restart would go unnoticed too often. The number of preceding messages serves the same purpose, it is much more reliable, and it also tells a new subscriber if it has missed any messages.
- **Asking an unknown publisher before its message is accepted.** This takes additional traffic and time, and it has to be done by every subscriber.
- **Keeping the states of more than two sessions of a publisher.** They pile up if a publisher keeps restarting, so a faulty node could take up the memory of its subscribers.
- **Ignoring the messages that match the previous session.** This takes less memory than keeping its state, but a subscriber may mistake the live session for the previous one, and then it would ignore the publisher.

### CRDT gossips

The topic to subject-ID mapping is done via a CRDT described in the formal specification/verification model. For the CRDT to function, nodes must periodically exchange their states with each other. For the related models and theory, refer to the `model/` directory.

#### Prior art

Distributed consensus:

- [SWIM](https://en.wikipedia.org/wiki/SWIM_Protocol)
- [HyParView](https://asc.di.fct.unl.pt/~jleitao/pdf/dsn07-leitao.pdf)
- [Epidemic broadcast trees](https://asc.di.fct.unl.pt/~jleitao/pdf/srds07-leitao.pdf)
- [Gossip-based peer sampling](https://www.inf.u-szeged.hu/~jelasity/cikkek/tocs05.pdf)
- [Cyclon](https://www.cs.unibo.it/babaoglu/courses/csns/resources/tutorials/cyclon.pdf)
- [Kademlia](https://en.wikipedia.org/wiki/Kademlia)
- [Chord](https://en.wikipedia.org/wiki/Chord_%28peer-to-peer%29)

Multicast group assignment to named topics:

- [Group Address Allocation Protocol (GAAP)](https://datatracker.ietf.org/doc/html/draft-ietf-pim-gaap-03)
- [Zeroconf Multicast Address Allocation Protocol (ZMAAP)](https://datatracker.ietf.org/doc/html/draft-ietf-zeroconf-zmaap-02)

## Security/threat model

All nodes are trusted and there are no malicious actors. The protocol is designed to be robust against network faults and adverse conditions, but not against intentional attacks.

Security features are likely to be introduced as optional extensions of the protocol at a later stage, once the core has stabilized. Feedback, suggestions, and feature requests are welcome on the [OpenCyphal Forum](https://forum.opencyphal.org).

## Implementation-specific notes

Pattern subscriptions are perhaps the most convoluted part of the library because patterns imply that a single
subscription can match multiple topics, and a single topic may match multiple subscriptions under different names.
The library introduces dynamically allocated coupling objects that link a topic with the matching subscribers.
Also, the library has to manage the lifetime of subscriptions created automatically on a pattern match;
such subscriptions and their topics are called "implicit" and they expire automatically when there is no
activity for a certain large predefined timeout. The timeout is not configurable because it follows from the interval
between the gossips, which is a protocol constant.
A topic also becomes implicit once it has neither local publishers nor verbatim subscribers left. The timeout is counted
anew from that moment in case the topic is advertised or subscribed to again soon. The logs belong to the topic, so it is
also kept for as long as any of them is needed. Unless there is a matching pattern subscriber, network activity does not
postpone the expiration, so the retention of unused topics is bounded. Adding a pattern subscriber does not restart
the timeout by itself; the network activity that follows, such as the scout responses, does.

```mermaid
classDiagram
direction LR
    class cy {
        +advertise()
        +subscribe()
    }
    class publisher {
        +publish()
    }
    class subscriber {
        +callback
    }
    class future {
        +callback
    }
    cy "1" o-- "*" _topic
    cy "1" o-- "*" _subscriber_root
    cy "1" --> "*" future
    _topic "1" o-- "*" _coupling
    _topic "1" <-- "*" publisher
    publisher "1" <-- "*" future
    _coupling "*" --> "1" _subscriber_root
    _subscriber_root "1" o-- "*" subscriber
    note "Automatically managed private entities are prefixed with '_'"
```
