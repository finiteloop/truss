# HTTP/1.x client exchange

Manage HTTP/1.x message boundaries and connection reuse over a byte stream. The package distinguishes informational heads from the final response and accounts for the body independently of transport reads. It provides a closing request writer and a reuse decision for sequential exchanges.

## Contract guarantees

A response head stays within the available input and head limit. Body steps consume at most the offered bytes and charge each consumed byte to exactly one budget, payload or framing.

Reuse requires an eligible response, a drained body, a live connection, and an empty unread window. A close-delimited response makes the connection ineligible. The caller supplies connection state and distinguishes clean EOF from transport failure. [Contract](http_transport.truss) · [Package cases](package.tests)
