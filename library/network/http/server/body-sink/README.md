# HTTP request body sink windows

Respect sink backpressure without losing HTTP framing progress. The application keeps the decoded content and corresponding wire bytes available until the sink has accepted the entire staged payload. The application owns sink publication and terminal error policy.

## Contract guarantees

Positive progress advances by exactly the acknowledged count. Partial progress retains the outstanding payload and releases no wire bytes. The final acknowledgment releases the entire staged wire span. Invalid or no-progress acknowledgments leave the window unchanged and release no input. [Contract](body_sink.truss) · [Reactor example](../request-plan/tests/reactor/README.md)
