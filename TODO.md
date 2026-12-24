# TODO

Findings of the harmful complexity audit of the library at commit `7c88153`, vetted by a second independent crew.
Nothing here is approved for implementation until it is marked as such. Items that are done or rejected are removed.

*Harmful complexity* is logic that makes the implementation more complex and the behavior more perplexing or
inconsistent than a simpler alternative that serves the user at least as well.

| ID | Summary | Severity | Recommendation | Status |
|----|---------|----------|----------------|--------|
| B6 | Long topic names with many components cause deep recursion | Medium | Limit the depth | Postponed |
| B11 | Long streams may use only one of the redundant UDP interfaces | Low | To be discussed | New |
| C1a | Example server crashes if a response cannot be retransmitted | Medium | Implement | Next |
| C1b | Answered request may change to a failed one | Medium | Implement | Next |
| C1c | Future callbacks are invoked while the operation is still pending | Medium | Implement, disputed | Deferred |
| C2 | Only ordered subscribers report `CY_ERR_MEMORY` through the future | Low | Implement with C1c, disputed | Deferred |
| C3 | Received ACK is discarded if its sender cannot be recorded | Medium | Implement | Next |
| C5 | Failed scouts are only retried when subscribing again | Low | Implement, disputed | Deferred |
| C6 | Failed ACK transmissions are not reported via diagnostics | Low | Implement | Next |
| C7 | Malformed pins silently become a part of the topic name | Low | Document only | Next |
| C8 | `cy_name_join()` reserves space for a separator that may not be needed | Low | Implement | Next |

Dependencies: C6 before C1c and C2; C1c together with C2. C5 and C7 also apply to PyCyphal.

## Bugs

### B6. Long topic names with many components cause deep recursion

WKV recurses once per name component, and the names come from the network. If a node has a subscriber to a pattern with
`>`, then one gossip with an unknown name is sufficient. The same applies to `wkv_match()` if there are such topics.

- Evidence: on 32-bit x86 with `-Os`, the peak stack usage of a node with a subscriber to `/>` was 6.8 KB after a gossip
  with a name of 2 components, and 22.4 KB with 100 components, which is the most that fits into 200 characters. On
  Cortex-M4 with `-Os`, this is about 120 bytes per component, so about 12 KB (estimated from the stack frames). The old
  version of WKV is about the same with `-Os` and uses more with `-O2`.
- Options: limit the number of components in a name, or document the stack usage.

### B11. Long streams may use only one of the redundant UDP interfaces

Libudpard discovers all endpoints of a remote while the session is live, so they are normally all known. The only
exception, assuming that all interfaces are working, is the very first message received from a remote: it is passed to
the application before its duplicate arrives via the other interface, so the `remote` entry of the transfer only
contains the endpoint of the interface that has delivered it first.

This only matters if this message starts a long-running stream: the breadcrumb keeps the endpoints that were known at
the beginning, so all responses are sent via one interface even though more of them are available. If this interface
fails, the stream fails with it.

## Harmful complexity

### C1. Future callbacks are invoked while the operation is still pending

If a retransmission cannot be sent, or if the event loop is late, `publish_future_timeout()` and
`respond_future_timeout()` invoke the user callback while the future is not done yet. The operation then continues. This
behavior is documented and was deliberately kept in #61.

#### C1a. Example server crashes if a response cannot be retransmitted

`on_response_future_update()` in `example_streaming_server.c` clears `pending_response` before checking if the future is
done, so the next callback causes an assertion failure. Besides, `example_streaming_client.c` reports that the request
is delivered in this case, which is incorrect.

Proposal: clear `pending_response` only when the future is done, and correct the message in the client.

#### C1b. Answered request may change to a failed one

`request_publish_callback()` reports the delivery failure and transient errors even if a response has already been
received. An application that checks the error first will discard a valid response. See `test_api_rpc_e2e_r15_...`.

Proposal: ignore the errors of the request publication after the first response. One test has to be changed.

#### C1c. Remove the callbacks for transient errors

- Both streaming examples handle these callbacks incorrectly, and they already caused a serious defect that was fixed in
  #61: `cy_future_destroy()` cannot be used as a callback because it would cancel the operation on the first transient
  error.
- `CY_ERR_LAG` is only reported if the event loop wakes up within the last ACK timeout before the deadline.

Proposal: invoke the callback only when the future is done, so that a callback always means that there is a result.
Report the transient errors and lag via the diagnostics, and remove `CY_ERR_LAG`. The internal `compromised` flag must
be kept.

Costs: this is a breaking API change; about 17 test cases have to be changed; the application will no longer know which
operation is affected by a transient error. One of the two reviewers recommends keeping the current contract for this
reason. Existing callbacks that ignore pending futures will keep working.

### C2. Only ordered subscribers report `CY_ERR_MEMORY` through the future

If a message is dropped because the reordering state or slot cannot be allocated, the error is reported both via the
diagnostics and via the future. If the deduplication state cannot be allocated, or if this happens to a response, only
the diagnostics are used.

- If the application uses `cy_arrival_borrow()`, the previous message is still stored in the future, so an application
  that does not check the error will process it twice. The same applies to `CY_ERR_LIVENESS`, which has to be documented
  regardless.
- Reliable messages will be retransmitted, so the error is often a false alarm.

Proposal: only use the diagnostics. The `error` field of the subscriber can then be removed. This is required for C1c to
be consistent.

Costs: an ordered subscriber will not be notified that a message was dropped, although other gaps are not reported
either; three test cases have to be changed. One of the two reviewers recommends only clarifying the documentation.

### C3. Received ACK is discarded if its sender cannot be recorded

If `on_message_ack()` cannot allocate the association, it returns before notifying the pending future. Unless another
ACK arrives later, the publisher reports `CY_ERR_DELIVERY` even though it has received the ACK. This also applies to
`cy_request()`. The code contains a comment that justifies this behavior.

Proposal: keep reporting the error via the diagnostics, but notify the future regardless. No existing tests have to be
changed; a new one is needed.

### C5. Failed scouts are only retried when subscribing again

If a scout cannot be sent, `ensure_subscriber_root()` sets the `needs_scouting` flag, which is only checked when the
application subscribes to the same pattern again. A scout that is lost on the network is never retried. Without a scout,
discovery takes up to about 50 seconds. The retry is intentional and covered by two tests.

- The scout is sent before the subscriber is coupled with the existing topics, so it is sent even if `cy_subscribe()`
  then fails. This is harmless.

Proposal: send one scout per new pattern after the subscription has succeeded, and remove the flag.

Costs: the application will not be able to retry by subscribing again. One of the two reviewers recommends keeping the
flag for this reason.

### C6. Failed ACK transmissions are not reported via diagnostics

If a gossip, a scout, or a retransmission cannot be sent, it is reported via `async_error`. `send_message_ack()` and
`send_response_ack()` only write to the trace, which is disabled by default. This applies to both ACKs and NACKs.

Proposal: use `async_error` for them as well. Two test cases have to be changed.

This will not reveal network congestion because the transport libraries drop the old transfers without reporting an
error if the queue is full; for the same reason, the number of reports is not expected to be large.

### C7. Malformed pins silently become a part of the topic name

`foo#7` is the topic `foo` pinned to the subject 7, but `foo#007` and `foo#9000` are non-pinned topics with these
literal names. The README says that such pins are not allowed, but no error is reported. This is intentional, covered by
tests, and PyCyphal does the same.

Proposal: describe the actual behavior in the README. Accepting leading zeros, as was proposed initially, would change
the identity of existing topics while leaving the out-of-range pins as they are.

### C8. `cy_name_join()` reserves space for a separator that may not be needed

With a destination of one byte, joining `a` with an empty string fails, but joining an empty string with `a` succeeds.
As a result, if the home is exactly 200 characters long, `cy_subscribe()` accepts `~` while `cy_advertise()` does not.

Proposal: compute the resulting length first and compare it with the size of the destination once.
`test_name_join_zero_dest_size` and `test_name_join_buffer_size_one` have to be changed.
