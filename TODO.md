# TODO

Findings of the harmful complexity audit of the library at commit `7c88153`, vetted by a second independent crew, and
other deferred work.
Nothing here is approved for implementation until it is marked as such. Items that are done or rejected are removed.

*Harmful complexity* is logic that makes the implementation more complex and the behavior more perplexing or
inconsistent than a simpler alternative that serves the user at least as well.

| ID | Summary | Severity | Recommendation | Status |
|----|---------|----------|----------------|--------|
| B11 | Long streams may use only one of the redundant UDP interfaces | Low | To be discussed | New |
| C1c | Future callbacks are invoked while the operation is still pending | Medium | Implement, disputed | Deferred |
| C2 | Only ordered subscribers report `CY_ERR_MEMORY` through the future | Low | Implement with C1c, disputed | Deferred |
| C5 | Failed scouts are only retried when subscribing again | Low | Implement, disputed | Deferred |
| D1 | Late messages from before a restart of the publisher replace the state of the new session | Low | To be discussed | Deferred |
| D2 | Subscribers that tolerate duplicates cannot do without the log | Low | To be discussed | Deferred |
| D3 | The memory for the reception states is not bounded explicitly | Low | To be discussed | Deferred |

Dependencies: C1c together with C2. C5 also applies to PyCyphal.

## Bugs

### B11. Long streams may use only one of the redundant UDP interfaces

Libudpard discovers all endpoints of a remote while the session is live, so they are normally all known. The only
exception, assuming that all interfaces are working, is the very first message received from a remote: it is passed to
the application before its duplicate arrives via the other interface, so the `remote` entry of the transfer only
contains the endpoint of the interface that has delivered it first.

This only matters if this message starts a long-running stream: the breadcrumb keeps the endpoints that were known at
the beginning, so all responses are sent via one interface even though more of them are available. If this interface
fails, the stream fails with it.

## Harmful complexity

### C1c. Future callbacks are invoked while the operation is still pending

If a retransmission cannot be sent, or if the event loop is late, `publish_future_timeout()` and
`respond_future_timeout()` invoke the user callback while the future is not done yet. The operation then continues. This
behavior is documented and was deliberately kept in #61.

- Both streaming examples used to handle these callbacks incorrectly, and they already caused a serious defect that was
  fixed in #61: `cy_future_destroy()` cannot be used as a callback because it would cancel the operation on the first
  transient error.
- `CY_ERR_LAG` is only reported if the event loop wakes up within the last ACK timeout before the deadline.

Proposal: invoke the callback only when the future is done, so that a callback always means that there is a result.
Report the transient errors and lag via the diagnostics, and remove `CY_ERR_LAG`. The internal `compromised` flag must
be kept.

Costs: this is a breaking API change; about 17 test cases have to be changed; the application will no longer know which
operation is affected by a transient error. One of the two reviewers recommends keeping the current contract for this
reason. Existing callbacks that ignore pending futures will keep working.

### C2. Only ordered subscribers report `CY_ERR_MEMORY` through the future

If a message is dropped because the reordering state or slot cannot be allocated, the error is reported both via the
diagnostics and via the future. If the message cannot be recorded in the log, or if this happens to a response, only
the diagnostics are used.

- If the application uses `cy_arrival_borrow()`, the previous message is still stored in the future, so an application
  that does not check the error will process it twice. The same applies to `CY_ERR_LIVENESS`, which has to be documented
  regardless.
- Reliable messages will be retransmitted, so the error is often a false alarm.

Proposal: only use the diagnostics. The `error` field of the subscriber can then be removed. This is required for C1c to
be consistent.

Costs: an ordered subscriber will not be notified that a message was dropped, although other gaps are not reported
either; three test cases have to be changed. One of the two reviewers recommends only clarifying the documentation.

### C5. Failed scouts are only retried when subscribing again

If a scout cannot be sent, `ensure_subscriber_root()` sets the `needs_scouting` flag, which is only checked when the
application subscribes to the same pattern again. A scout that is lost on the network is never retried. Without a scout,
discovery takes up to about 50 seconds. The retry is intentional and covered by two tests.

- The scout is sent before the subscriber is coupled with the existing topics, so it is sent even if `cy_subscribe()`
  then fails. This is harmless.

Proposal: send one scout per new pattern after the subscription has succeeded, and remove the flag.

Costs: the application will not be able to retry by subscribing again. One of the two reviewers recommends keeping the
flag for this reason.

## Improvements

### D1. Late messages from before a restart of the publisher replace the state of the new session

If a message is still in transit while its publisher restarts, it may arrive after the first messages of the new session.
It does not match the new session, so the subscriber mistakes it for another restart and replaces the state. Then, a
message may be delivered twice, and ordered subscribers may deliver messages in the wrong order; see "Restart of the
publisher" in `model/LIMITS.md`.

Proposal: remember the range of the first tag of the previous session until its state would have expired, and ignore the
messages that match it.

Costs: about 24 bytes per publisher, which do not fit into the 64-byte block of `session_t` on 32-bit platforms. Only the
last restart is covered.

### D2. Subscribers that tolerate duplicates cannot do without the log

Every publisher of reliable messages takes memory at the subscriber, and if there is none, its messages are refused. This
is unnecessary if the application can tolerate duplicates, e.g., because its operations are idempotent.

Proposal: let the application opt out when subscribing. Every reliable message is then delivered and acknowledged when it
arrives, including the repeated ones, and no state is kept.

- The state is shared by all subscribers on the topic, so it can only be omitted if all of them have opted out.
- Ordered subscribers always need the state.
- If the application unsubscribes, the messages that it has accepted before can no longer be acknowledged again, so the
  publisher may be told that they are not delivered.

### D3. The memory for the reception states is not bounded explicitly

The logs of accepted messages and responses grow on demand, and only the heap limits their size. Safety-critical nodes
need an explicit bound because the standards for such software require that the resource consumption of each component is
bounded.

Proposal: a configurable limit, expressed either as the amount of memory or as the number of objects.

- Reaching the limit is not a normal occurrence. It means that the system is operating under a fault in a degraded mode,
  so the limit has to be chosen for the worst case that the system is designed for, e.g., the longest loss of
  connectivity at the highest message rate, and not for normal operation.
- The behavior should be the same as if there was no memory: new messages are refused until there is enough room again,
  so that they can be retransmitted, and the error is reported via the diagnostics. Old entries must not be removed,
  otherwise the messages that are accepted already could be delivered twice; see "Rejected alternatives" in
  `model/DESIGN.md`.
