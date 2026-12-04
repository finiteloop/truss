# Streaming UTF-8

Recognize strict UTF-8 across arbitrary input offers, including splits inside a scalar. Keep the returned cursor between offers. At EOF, a pending continuation means the stream ended inside a scalar. A malformed result reports how many bytes were examined, including the rejected byte.

## Contract guarantees

Each byte transition establishes its exact classification and next cursor, including the special continuation ranges needed to exclude overlong forms, surrogates, and code points above U+10FFFF. After a chunk examines a byte, each special continuation bound identifies the exact last examined lead and its pending continuation count. A malformed byte resets the cursor. An empty offer leaves it intact. The work bound is one transition per examined byte plus one unit per offer, including empty offers.

For every admitted cursor and offer, `accept_chunk` proves the exact count through the first malformed byte or the exact final cursor when the entire offer is accepted. The ranked models describe successive byte transitions. The provider connects the shipping loop to those models using the checked result of each `accept` call. A malformed result resets the cursor. [Caller proof](tests/chunks/main.truss)

The checked partition fixture proves that complete ordered offer schedules over the same bytes give the same final cursor and first malformed offset in its state fold. Native cases compare that fold to `accept_chunk`. The checked correspondence between the partition fold and the ranked chunk models remains open.

[Contract](streaming_utf8.truss) · [Partition proof](tests/partition/partition.truss) · [Native comparison](tests/partition/main.truss)

```sh
truss test library/encoding/streaming-utf8
```
