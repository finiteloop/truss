# HTTP/2 frame turns

Connect HTTP/2 frame boundaries to a transport that can pause partway through a read or write. The transport retains partial frames and queued bytes across turns. An identical retry requires the pending bytes and offer to stay stable.

## Contract guarantees

The next read extent stays within receive capacity. A write offer stays within the queued frame and the transport's quantum. Only a positive count within the offer advances the cursor, and it advances by exactly that count. [Contract](frame_turn.truss) · [Linux check](check-linux.sh) · [Reactor fixture](../tests/reactor/README.md)
