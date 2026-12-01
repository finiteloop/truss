# Truss standard library

Choose a package by task. Its README explains the contract guarantees you can use from application code. The library reference covers provider bindings and target requirements.

| Area | Packages |
| --- | --- |
| [Archives](archive/) | [Archive paths](archive/path/), [Tar](archive/tar/), [PAX](archive/tar/pax/), [ZIP](archive/zip/), [ZIP64](archive/zip/zip64/), [ZIP writer](archive/zip/writer/), [ZIP extraction](archive/zip/extract/) |
| [Collections](collections/) | [Vec](collections/vec/), [Deque](collections/deque/), [Heap](collections/heap/), [Map](collections/map/), [OwningMap](collections/owning-map/), [OwningSet](collections/owning-set/), [ScalarMap](collections/scalar-map/), [ByteMap](collections/byte-map/), [Sort](collections/sort/), [WordCounts](collections/word-counts/) |
| [Compression](compress/) | [DEFLATE](compress/deflate/), [Gzip](compress/gzip/), [Zlib](compress/zlib/) |
| [Cryptography](crypto/) | [SHA-256](crypto/sha256/), [HMAC-SHA-256](crypto/hmac-sha256/), [PBKDF2-SHA-256](crypto/pbkdf2-sha256/), [System randomness](crypto/random/) |
| [Database](database/) | [SQL](database/sql/), [SQLite](database/sqlite/), [PostgreSQL](database/postgres/), [Connection pools](database/sql/pool/owned/) |
| [Encoding](encoding/) | [Byte order](encoding/byte-order/), [UTF-8](encoding/utf8/), [Streaming UTF-8](encoding/streaming-utf8/), [JSON](encoding/json/), [JSON streams](encoding/json-stream/), [Typed JSON](encoding/json-codec/), [CSV](encoding/csv/), [Numbers](encoding/numbers/), [Decimal](encoding/decimal/), [Base64](encoding/base64/), [Hex](encoding/hex/), [Varint](encoding/varint/), [Journal frames](encoding/journal-frame/) |
| [Hashing](hash/) | [Adler-32](hash/adler32/), [CRC-32 and CRC-32C](hash/crc32/) |
| [HTML](html/) | [Templates](html/template/) |
| [HTTP](network/http/) | [Client](network/http/client/), [HTTPS service](network/http/server/), [Routing](network/http/router/), [HTTP/1 request admission](network/http/server/request-plan/), [HTTP/2 framing and streams](network/http/two/), [HPACK](network/http/two/hpack/) |
| [I/O](io/) | [Paths](io/paths/), [Files](io/files/), [Rooted directories](io/rooted-files/), [File publication](io/file-publication/), [Buffered bytes](io/buffered-bytes/), [Streams](io/stream/) |
| [Logging](log/) | [Structured records](log/structured/), [Standard streams](log/sink/) |
| [Memory](memory/) | [Arena](memory/arena/), [Bytes](memory/bytes/), [OwnedBuffer](memory/owned-buffer/), [Memory regions](memory/regions/) |
| [MIME](mime/) | [Media types](mime/media-type/), [Multipart](mime/multipart/) |
| [Network](network/) | [IP addresses](network/ip-address/), [DNS](network/dns/), [Configured DNS client](network/dns/configured/client/), [TCP](network/tcp/), [UDP](network/udp/), [Unix sockets](network/unix-socket/), [Poll](network/poll/), [URLs](network/url/) |
| [System](system/) | [Time and deadlines](system/time/), [Clocks](system/clock/), [Cancellation](system/cancellation/), [Signals](system/signal/), [Arguments](system/args/), [Environment](system/env/), [Subprocesses](system/subprocess/), [Process workers](system/process-workers/), [Pipes](system/pipe/) |
| [Testing](testing/) | [Byte assertions](testing/assertions/), [Scripted HTTP](testing/http/) |
| [Text](text/) | [UTF-8 strings](text/utf8-string/), [Formatting](text/format/), [Unicode](text/unicode/), [Case conversion](text/unicode/case/), [Case folding](text/unicode/casefold/), [Normalization](text/unicode/normalization/), [Regular expressions](text/regexp/) |
| TLS | [Streams](network/tls-stream/), [Reactor](network/tls-stream/reactor/), [macOS client](network/tls/), [Darwin Keychain server](network/tls-server/), [Engine boundary](network/tls-stream/engine/backend/) |

[Package IDs and versions](../truss.workspace) · [Using the standard library](../docs/language/reference-library.md) · [Foreign dependencies](../docs/language/reference-library.md#foreign-dependencies)
