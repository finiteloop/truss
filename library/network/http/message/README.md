# HTTP message body accounting

Apply one body-length policy to messages from either HTTP version. The framer recognizes the message boundary. This package accounts for decoded body bytes against the declared length or the application's limit.

## Contract guarantees

A declared length above the limit prevents admission. Each accepted offer deducts exactly its byte count. A fixed-length body completes at its declared length, and a body without a length completes at the framer's boundary. Over-limit offers and premature fixed-length endings commit no bytes and preserve the budget. [Contract](http_message.truss) · [Package cases](package.tests)
