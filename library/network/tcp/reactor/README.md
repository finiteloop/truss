# Bounded TCP reactor

Wait for readiness on an IPv4 listener and up to two accepted streams under one owner. A readiness notification permits a transfer attempt, which can still report would-block. Clip each wait to the application’s deadline. One wait accepts up to 50 milliseconds.

## Contract guarantees

A readiness event identifies a slot and its registration generation. The provider checks the generation before dispatch so an event from a retired stream cannot target its replacement. Stale receives preserve the destination, and progress counts fit the offered slice.

An optional wake pipe lets another process interrupt a wait. A confirmed wake takes precedence over socket events and stays latched for that wake owner. The provider relies on live descriptors and the host’s readiness and transfer semantics. [Public contract](reactor.truss) · [Registration contract](../../poll/poll_slots.truss) · [Native wake fixture](../../http/server/request-plan/tests/reactor/README.md)
