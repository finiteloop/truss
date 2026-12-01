# HTTP/2 server request bodies

Enforce Content-Length when a request declares it. Otherwise enforce a server quota. The body budget counts application content and leaves HTTP/2 padding to flow control. [Receive flow](../../receive-flow/README.md)

## Contract guarantees

A successfully declared length equals the decimal Content-Length, and a representable length above quota has its own outcome. Each accepted content extent reduces the remaining budget by exactly its size. A declared body can end only at its stated length, while an undeclared body can end with quota remaining. Excess content and repeated or premature endings produce no replacement state. [Contract](server_request_body.truss) · [Package cases](package.tests)
