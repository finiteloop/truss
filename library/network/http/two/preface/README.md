# HTTP/2 connection preface

At startup each HTTP/2 peer sends its initial settings. The client precedes its SETTINGS frame with connection magic. The session applies and acknowledges received settings. [Peer settings](../settings/README.md) · [Connection preface](https://www.rfc-editor.org/rfc/rfc9113.html#section-3.4)

## Contract guarantees

A ready preface read returns a bounded SETTINGS payload at the offset for the peer's role. Its length counts whole entries and its end identifies where framing resumes.

Writing the default preface produces the exact client magic when required and the exact empty SETTINGS frame for either role. It preserves bytes beyond the written extent and leaves an undersized destination unchanged. [Contract](http_two_preface.truss)
