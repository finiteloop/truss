# Streaming chunked request bodies

Decode a chunked HTTP/1.1 request incrementally. Applications can stream content as it arrives and defer acceptance until the decoder reaches the end of the trailers. Any pipelined request remains available for the next exchange. The provider distinguishes malformed syntax, premature EOF, and exceeded limits. [HTTP chunked coding](https://www.rfc-editor.org/rfc/rfc9112.html#section-7.1)

## Contract guarantees

Consumed bytes stay within the offer, with payload in the leading portion. The body budget is charged for exactly that payload and the framing budget for the other consumed bytes. Retained metadata stays within its capacity and contains no completed line delimiter. [Contract](http_chunked_body.truss) · [Reactor example](../request-plan/tests/reactor/README.md)
