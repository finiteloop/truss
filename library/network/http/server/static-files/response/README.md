# Static file responses

Serve a stable file representation with conditional requests and one GET byte range. The provider evaluates entity-tag preconditions before applying a range. HEAD reports the full representation length with no content. A valid unsatisfiable range produces 416, while unsupported range forms fall back to the full representation. The application opens the file and serves any selected bytes from that same representation.

## Contract guarantees

A selected range stays within the representation. A 200 plan spans the whole file, a 206 plan selects a nonempty range and sends a body, and 304, 412, and 416 plans send no body. A failed head write preserves the output. Native cases check conditional decisions and serialized fields. [Contract](static_response.truss) · [Package cases](package.tests)
