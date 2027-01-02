# Known limits

This is a catalog of the known scenarios where the delivery guarantees of the session layer do not hold and which are not considered defects. Each entry explains why there is no attempt to rectify it. The mechanisms involved are described in `DESIGN.md`. The numbers are only given in the examples; they depend on the implementation and its configuration. What is said about messages also applies to responses unless noted otherwise.

A scenario does not belong here merely because it is pathological. There must be a reason to accept it:

- 🪐 **Contrived**: it takes such an unlikely combination of circumstances that a fix is not worth the added complexity (even for a hypothetical safety-critical application).
- ⛔ **Inherent**: it cannot be fixed at this layer.
- ⚖️ **Tradeoff**: the alternative is worse.

Anything that is neither listed here nor documented in the API is a defect and should be reported.

In the diagrams, time runs from top to bottom, `:` skips a part of it, `x` marks a loss, and an arrow that continues further down is a delay. Acknowledgments are only shown where they matter.

## Message loss

Unless noted otherwise, the publisher finds out because the message is not acknowledged. If there are several subscribers, it only finds out if none of them has acknowledged the message.

### ⛔ Lack of memory

A message is lost if the subscriber does not have enough memory to remember that it has accepted it at any time until the deadline.

_Example_: all memory is used by the application, and the deadline is one second.

_Why accepted_: otherwise, the message could be delivered again when it is retransmitted.

### 🪐 Overtaken message to an unknown subscriber

If a message has been acknowledged by all subscribers that the publisher knows, it tells everyone that the message is finished. A subscriber that the publisher does not know yet ignores the message if it arrives after many newer ones.

_Example_: 2000 messages per second are published. One of them is delayed by 200 ms on its way to a subscriber that has just joined, whereas the other subscriber has already acknowledged it.

```text
Known subscriber       Publisher        New subscriber
       |                   |                   |
       |<------ M1 --------|--- M1 ---.        |
       |------- ACK ------>|          |        |  M1 is finished, as nobody else is known
       |<------ M2... -----|----------|------->|  Many newer messages tell that M1 is finished
       |                   |          '------->|  M1 is refused
```

_Why accepted_: the publisher does not wait for unknown subscribers anyway. If the message had been lost instead of delayed, it would not have been retransmitted. Responses are not affected.

### ⚖️ Subscriber that has been unreachable for a while

If a subscriber misses several messages in a row, the publisher stops waiting for it until it is heard again. In the meantime, a message is complete as soon as another subscriber acknowledges it, so it is not retransmitted for the one that is not reachable, regardless of the deadline.

_Example_: one of two subscribers is not reachable for a minute, and the messages have a deadline of 10 seconds. Those that are published a few seconds before the connection is restored are not delivered to this subscriber, although there is enough time left.

```text
 Subscriber 1          Publisher         Subscriber 2
       |                   |                   |
       |<------ M1 --------|------- M1 --x     |  Subscriber 2 is not reachable
       |------- ACK ------>|                   |
       |                   |------- M1 --x     |  Retries until the deadline
       :                   :                   :  Same with several others, then the publisher stops waiting for subscriber 2
       |<------ M9 --------|------- M9 --x     |
       |------- ACK ------>|                   |  M9 is complete, so there are no retries
       |                   |                   |  Subscriber 2 is reachable again in time but it does not get M9
```

_Why accepted_: this is intended, as reliable delivery only applies to the subscribers that the publisher knows at the moment. It cannot tell this case from a subscriber that is gone for good. If it waited for those, every message would remain pending until its deadline. DDS has fundamentally the same limitation, but the details differ; e.g., it relies on timeouts rather than on the number of missed messages. Responses are not affected.

_Possible solution_: let the application adjust how many messages a subscriber may miss before the publisher stops waiting for it; see `assoc_slack_limit` in `cy.c`. To be effective, this has to be more than the number of messages whose deadlines pass while the subscriber is not reachable, so it depends on the message rate. This is left as future work until it is needed.

### 🪐 Millions of newer messages

A message can only be recovered until a very large number of newer messages have been published on the topic, because the publisher cannot express larger distances.

_Example_: 10000 messages per second are published with a deadline of 10 minutes, and the connection is lost for 8 minutes. The first messages that are published after the loss of the connection are not delivered.

_Why accepted_: it takes a high message rate throughout a long loss of connectivity. Responses are not affected.

### ⚖️ Restart of the publisher

A message from before a restart of the publisher arrives after the first ones from after the restart. Normally, this does not affect the newer messages. However, if the subscriber has not received anything from before the restart, or has forgotten it already, then it mistakes the late message for another restart. Therefore, ordered subscribers stop waiting for the messages that are missing at the moment, and refuse them if they arrive later.

_Example_: a publisher restarts within a second. The only message that a new subscriber would have received from before the restart is delayed in a redundant network by two seconds.

```text
Publisher                  Ordered subscriber
    |                                |
    |---- A1 ---.                    |
 Restart        |                    |
    |---- B1 ---|------------------->|  Delivered
    |---- B2 ---|----x               |
    |---- B3 ---|------------------->|  Held because B2 is missing
    |           '------------------->|  A1 looks like another restart, so B3 and A1 are delivered without waiting for B2
    |---- B2 ----------------------->|  Refused because B3 is delivered already
```

_Why accepted_: otherwise, whatever is held when a publisher restarts would be delivered after the newer messages. Subscribers cannot know which of the two sessions is the older one. Besides, it takes an unusual delay in addition to a very fast restart. Responses are not affected.

### ⛔ Change of the CAN node-ID of a client

If a client changes its node-ID, the responses are still sent to the old one. The new owner of the old node-ID replies with a NACK because it does not know the request, so the server stops although the client is still listening.

_Example_: a new node joins the bus with the node-ID that is already used by a client that receives a stream, so the client chooses another one.

```text
Server                 Client             New node
   |                      |                   |
   |---- Responses ------>|                   |  The node-ID of the client is 42
   |                      |                   |  The new node joins with the same node-ID
   |                      |                   |  The client changes its node-ID to 43
   |---- Responses -------|------------------>|  The server still uses the node-ID 42
   |<--- NACK ------------|-------------------|  The server stops, but the client is still waiting
```

_Why accepted_: the node-ID is the only identity that a CAN transfer carries. Cyphal/UDP is not affected.

### ⛔ Failure of a redundant CAN interface

A node only listens to a given remote via one interface at a time. If this interface fails, everything that arrives via the other one is ignored until the first one has been silent for a while, including acknowledgments.

_Example_: one of the two interfaces of a node is disconnected. Some of the messages with a deadline of 1 second that are published right after that are lost, although the other interface is working.

```text
Publisher                       Subscribers
    |                                |
    |---- M1 via interface 1 ------->|  Delivered
    |---- M1 via interface 2 ------->|  Ignored
    |---- M2 via interface 1 --x     |  Interface 1 of the publisher has failed
    |---- M2 via interface 2 ------->|  Ignored, and so are the retries to everyone until the deadline
    :                                :
    |---- M3 via interface 2 ------->|  Delivered, as interface 1 has been silent for a while
```

_Why accepted_: the copies sent via the redundant interfaces may be delayed relative to each other, so switching immediately would cause duplicates. Cyphal/UDP is not affected.

## Message duplication

### ⛔ Transit longer than expected

A message may be delivered twice if one of its copies arrives after a delay that is longer than the configured maximum. Ordered subscribers may deliver it after a newer one.

_Example_: a node has a redundant interface that is disconnected. The driver keeps a message for 10 minutes until the interface is connected again, although the deadline has passed. In the meantime, the message is delivered via the other interface, and the publisher goes silent.

```text
Publisher                        Subscriber
    |                                |
    |---- M1 via interface 1 ------->|  Delivered
    |---- M1 via interface 2 ---.    |
    :                           |    :  The publisher is silent, so M1 is forgotten
    |                           '--->|  Delivered again
```

_Why accepted_: the subscriber has to forget the message at some point. The maximum can be configured.

_Recommendation_: drivers should keep track of the deadline of each frame, and drop the frame when it is over. Otherwise, stale frames are sent as soon as the connection is restored. This is usually possible on microcontrollers. SocketCAN is a notable exception, as the frames that have been passed to the kernel do not normally expire. ARINC 664 Part 7 has similar provisions for the case of a link failure: end systems continue to transmit, and switches discard the buffered frames.

### 🪐 Extremely long deadline

The publisher cannot announce more than several hours. If the deadline is later than that, the acknowledgment of a message is lost, and no copy of it is received for that long, then it is delivered again. If nothing at all is received from the publisher for that long, then ordered subscribers may also deliver a message after a newer one.

_Example_: the deadline is 2 days, and the connection is lost for 20 hours right after the message is delivered.

_Why accepted_: the announced time could be longer, but then a publisher that is gone for good would be remembered for days.

### ⛔ Change of the CAN node-ID

A message is delivered twice if its acknowledgment is lost and the publisher changes its node-ID before the retry.

_Example_: a new node joins the bus with the node-ID that is already used by the publisher, so the publisher chooses another one.

_Why accepted_: the node-ID is the only identity that a CAN transfer carries, so the publisher appears to be a new node. Cyphal/UDP is not affected.

## False success

The publisher is told that the message is delivered, but the application has not received it.

### 🪐 Ordered subscriber destroyed too early

An ordered subscriber acknowledges a message when it is accepted, which may be before it is delivered to the application.

_Example_: message 3 arrives before message 2, so it is acknowledged and held. The application destroys the subscriber before the reordering window expires.

```text
Publisher                  Ordered subscriber
    |                                |
    |---- M2 ---x                    |
    |---- M3 ----------------------->|  Held because M2 is missing
    |<--- ACK -----------------------|  The publisher considers M3 delivered
    |                                |  The subscriber is destroyed along with M3
```

_Why accepted_: the application has chosen to stop listening. Applications that rely on the acknowledgments rarely use ordered subscribers.

## False failure

The sender is told that the message is not delivered, although it is.

### ⛔ Loss of all acknowledgments

The sender cannot distinguish the loss of a message from the loss of its acknowledgment.

_Example_: a message is delivered at the last attempt before the deadline, and the acknowledgment is lost.

_Why accepted_: this is the two generals' problem.

### ⚖️ Subscriber destroyed right after the delivery

When its last subscriber is destroyed, a node stops listening to the topic, so it only receives the next copy of a message if the publisher sends it directly to this node instead of everyone. This requires that the publisher already knows the subscriber, and that it is not waiting for any others. Otherwise, a lost acknowledgment cannot be repeated, and the message is considered lost unless another subscriber has acknowledged it.

_Example_: an application subscribes, waits for a single message, and destroys the subscriber. The acknowledgment is lost.

```text
Publisher                       Subscriber
    |                                |
    |---- M1 ----------------------->|  Delivered, and the subscriber is destroyed
    |       x-- ACK -----------------|
    |---- M1 to everyone ----------->|  Ignored, as the node does not listen to the topic anymore
    :                                :
    |                                |  The deadline is over, M1 is considered lost
```

_Why accepted_: the node would have to keep receiving messages that nobody needs for a while after each unsubscription. Applications can avoid this by keeping the subscriber for a little longer. Responses are not affected.

_Possible solution_: keep listening until the announced time of the accepted messages is over. This is not complete because the topic may move to another subject in the meantime. The changes in `cy.c`:

```diff
 // cy_topic_t
+    cy_us_t sub_awaited_until; // The publishers may still wait for the acks of what is in the log.

 // topic_sync_subject_reader()
-    if ((topic->couplings == NULL) && (topic->sub_reader != NULL)) {
+    if ((topic->couplings == NULL) && (topic->sub_reader != NULL) && (topic->sub_awaited_until < cy_now(cy))) {

 // topic_allocate(): the topic may have a subject reader without couplings
-            CY_ASSERT(topic->couplings != NULL);

 // on_message(), when a reliable message is accepted
+            topic->sub_awaited_until =
+              later(topic->sub_awaited_until, rxlog_expiration(now, log_timeout) - CY_CONFIG_TRANSIT_MAX_us);

 // poll()
+        if (topic->couplings == NULL) {
+            topic_sync_subject_reader(topic);
+        }
```

### ⚖️ Backlog of acknowledgments

If a node receives messages but cannot send anything for a while, the outgoing acknowledgments are accumulated, one per retry. When it can send again, the new ones have to wait until the old ones are sent.

_Example_: a node receives 10 messages per second over CAN at 125 kbit/s, but it cannot send anything for 30 seconds because the bus is busy with more important traffic. The acknowledgments of the messages that are published within the next 3 seconds arrive too late if the deadline is 1 second.

_Why accepted_: if the acknowledgments were discarded earlier, then messages with longer deadlines would be affected by shorter interruptions.

### 🪐 Reconnection of a redundant CAN interface

While a redundant interface is not working, the outgoing acknowledgments are accumulated for it. They are sent all at once as soon as it is working again. In the meantime, the remote may stick to this interface, so it ignores the newer acknowledgments and responses that arrive via the other one. The same happens if the interface only works for a moment and then fails again.

_Example_: a node acknowledges hundreds of messages while one of its two interfaces is disconnected, and then sends nothing for several seconds until it is reconnected. The acknowledgment of a message with a deadline of 1 second that is published right after that is ignored.

```text
Node                               Remote
  |                                   |
  |---- Old ACKs via interface 1 --.  |  Disconnected, so they are accumulated
  |---- Old ACKs via interface 2 --|->|  Accepted
  :                                |  :  Silence
  |                                '->|  Connected again, so the remote switches to interface 1
  |---- New ACK via interface 2 ----->|  Ignored
  |---- New ACK via interface 1 ----->|  Too late, as it has to wait for the old ones
```

_Why accepted_: it takes a burst of traffic that is followed by silence and by the reconnection shortly afterward, and it only affects short deadlines until the old acknowledgments are sent. Those whose deadline is over are not sent, provided that the driver drops them as well; see "Transit longer than expected".

## Harmless deviations

### 🪐 Late acknowledgment

A message may be reported as delivered although the acknowledgment has arrived after the deadline.

_Example_: the deadline is at 100 ms, the acknowledgment arrives at 101 ms, and the event loop does not run between 99 ms and 102 ms.

_Why accepted_: the message is indeed delivered.
