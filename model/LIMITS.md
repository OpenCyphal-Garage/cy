# Known limits

This is a catalog of the known scenarios where the delivery guarantees of the session layer do not hold and which are not considered defects. Each entry explains why there is no attempt to rectify it. The mechanisms involved are described in `DESIGN.md`. The numbers are only given in the examples; they depend on the implementation and its configuration.

A scenario does not belong here merely because it is pathological. There must be a reason to accept it:

- 🪐 **Contrived**: it takes such an unlikely combination of circumstances that a fix is not worth the added complexity (even for a hypothetical safety-critical application).
- ⛔ **Inherent**: it cannot be fixed at this layer.
- ⚖️ **Tradeoff**: the alternative is worse.

Anything that is neither listed here nor documented in the API is a defect and should be reported.

## Message loss

Unless noted otherwise, the publisher finds out because the message is not acknowledged. If there are several subscribers, it only finds out if none of them has acknowledged the message.

### ⛔ Lack of memory

A message is lost if the subscriber does not have enough memory to remember that it has accepted it at any time until the deadline.

_Example_: all memory is used by the application, and the deadline is one second.

_Why accepted_: otherwise, the message could be delivered again when it is retransmitted.

### 🪐 Overtaken message to an unknown subscriber

If a message has been acknowledged by all subscribers that the publisher knows, it tells everyone that the message is finished. A subscriber that the publisher does not know yet ignores the message if it arrives after many newer ones.

_Example_: 2000 messages per second are published. One of them is delayed by 200 ms on its way to a subscriber that has just joined, whereas the other subscriber has already acknowledged it.

_Why accepted_: the publisher does not wait for unknown subscribers anyway. If the message had been lost instead of delayed, it would not have been retransmitted.

### 🪐 Millions of newer messages

A message can only be recovered until a very large number of newer messages have been published on the topic, because the publisher cannot express larger distances.

_Example_: 10000 messages per second are published with a deadline of 10 minutes, and the connection is lost for 8 minutes. The first messages that are published after the loss of the connection are not delivered.

_Why accepted_: the publisher and the subscribers have to remember all pending messages, so this is only relevant if there are gigabytes of memory.

### ⚖️ Retry of a response older than the log

A lost response cannot be recovered once the client has seen a reliable one from the same server that is newer by the length of the log or more, even if that one had to be dropped due to lack of memory.

_Example_: 10 responses per second are sent with a deadline of 10 minutes, and the connection is lost for 5 minutes. When it is restored, some of the retries arrive after much newer responses, so they are refused.

_Why accepted_: the client no longer knows if it has already accepted the response, and delivering it twice is worse than losing it. A longer log takes more memory for every remote.

### 🪐 Too many newer messages

The publisher gives up on a message before its deadline if too many newer ones have been published on the topic, including best-effort ones.

_Example_: a reliable message with a deadline of 10 minutes is published on a topic that also carries 2000 best-effort messages per second, and the subscriber is not reachable for the first 5 minutes.

_Why accepted_: subscribers could mistake even later retries for a restart of the publisher and deliver the message again every time.

### ⛔ Change of the CAN node-ID of a client

If a client changes its node-ID, the responses are still sent to the old one. The new owner of the old node-ID replies with a NACK because it does not know the request, so the server stops although the client is still listening.

_Example_: a new node joins the bus with the node-ID that is already used by a client that receives a stream, so the client chooses another one.

_Why accepted_: the node-ID is the only identity that a CAN transfer carries. Cyphal/UDP is not affected.

### ⛔ Failure of a redundant CAN interface

A node only listens to a given remote via one interface at a time. If this interface fails, everything that arrives via the other one is ignored until the first one has been silent for a while, including acknowledgments.

_Example_: one of the two interfaces of a node is disconnected. Some of the messages with a deadline of 1 second that are published right after that are lost, although the other interface is working.

_Why accepted_: the copies sent via the redundant interfaces may be delayed relative to each other, so switching immediately would cause duplicates. Cyphal/UDP is not affected.

## Message duplication

### ⛔ Transit longer than expected

A message may be delivered twice if one of its copies arrives after a delay that is longer than the configured maximum. Ordered subscribers may deliver it after a newer one.

_Example_: a node has a redundant interface that is disconnected. The driver keeps a message for 10 minutes until the interface is connected again, although the deadline has passed. In the meantime, the message is delivered via the other interface, and the publisher goes silent.

_Why accepted_: the subscriber has to forget the message at some point. The maximum can be configured.

### 🪐 Extremely long deadline

The publisher cannot announce more than several hours. If the deadline is later than that and nothing is received from the publisher for that long, then a message whose acknowledgment is lost is delivered again. Ordered subscribers may deliver it after a newer one.

_Example_: the deadline is 2 days, and the connection is lost for 20 hours right after the message is delivered.

_Why accepted_: the announced time could be longer, but then a publisher that is gone for good would be remembered for days.

### 🪐 Restart of the publisher

If a message from before the restart of the publisher arrives after the first messages from after the restart, then either of them may be delivered twice if their acknowledgments are lost. Ordered subscribers may deliver them in the wrong order.

_Example_: a publisher restarts within a second. One of its last messages is delayed in a redundant network by two seconds.

_Why accepted_: it takes an unusual delay in addition to a very fast restart. The subscribers could remember the previous session as well, but this would add complexity to the reception of every message.

### ⛔ Change of the CAN node-ID

A message is delivered twice if its acknowledgment is lost and the publisher changes its node-ID before the retry.

_Example_: a new node joins the bus with the node-ID that is already used by the publisher, so the publisher chooses another one.

_Why accepted_: the node-ID is the only identity that a CAN transfer carries, so the publisher appears to be a new node. Cyphal/UDP is not affected.

## False success

The publisher is told that the message is delivered, but the application has not received it.

### 🪐 Ordered subscriber destroyed too early

An ordered subscriber acknowledges a message when it is accepted, which may be before it is delivered to the application.

_Example_: message 3 arrives before message 2, so it is acknowledged and held. The application destroys the subscriber before the reordering window expires.

_Why accepted_: the application has chosen to stop listening. Applications that rely on the acknowledgments rarely use ordered subscribers.

## False failure

The sender is told that the message is not delivered, although it is.

### ⛔ Loss of all acknowledgments

The sender cannot distinguish the loss of a message from the loss of its acknowledgment.

_Example_: a message is delivered at the last attempt before the deadline, and the acknowledgment is lost.

_Why accepted_: this is the two generals' problem.

### ⚖️ Backlog of acknowledgments

If a node receives messages but cannot send anything for a while, the outgoing acknowledgments are accumulated, one per retry. When it can send again, the new ones have to wait until the old ones are sent.

_Example_: a node receives 10 messages per second over CAN at 125 kbit/s, but it cannot send anything for 30 seconds because the bus is busy with more important traffic. The acknowledgments of the messages that are published within the next 3 seconds arrive too late if the deadline is 1 second.

_Why accepted_: if the acknowledgments were discarded earlier, then messages with longer deadlines would be affected by shorter interruptions.

### 🪐 Reconnection of a redundant CAN interface

While a redundant interface is not working, the outgoing acknowledgments are accumulated for it. They are sent all at once as soon as it is working again. In the meantime, the remote may stick to this interface, so it ignores the newer acknowledgments and responses that arrive via the other one. The same happens if the interface only works for a moment and then fails again.

_Example_: a node acknowledges hundreds of messages while one of its two interfaces is disconnected, and then sends nothing for several seconds until it is reconnected. The acknowledgment of a message with a deadline of 1 second that is published right after that is ignored.

_Why accepted_: it takes a burst of traffic that is followed by silence and by the reconnection shortly afterward, and it only affects short deadlines until the old acknowledgments are sent.

### ⚖️ Response forgotten by the client

A server may receive a NACK for a response that the client has accepted, if the acknowledgment is lost and the client no longer remembers the response when the retry arrives.

_Example_: the client accepts a response, destroys the request, and the connection is lost for 11 minutes.

_Why accepted_: the records of completed requests have to be discarded at some point to keep the memory usage bounded. The client is no longer listening anyway.

## Harmless deviations

### 🪐 Late acknowledgment

A message may be reported as delivered although the acknowledgment has arrived after the deadline.

_Example_: the deadline is at 100 ms, the acknowledgment arrives at 101 ms, and the event loop does not run between 99 ms and 102 ms.

_Why accepted_: the message is indeed delivered.
