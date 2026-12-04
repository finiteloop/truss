# Linux amd64 SQLite version image writer

Run `check.sh BOOTSTRAP SELF_HOSTED APPROVED_PROBE BUNDLE CACHED_LINUX_IMAGE_ID`
from an ARM64 Darwin checkout. The probe supplies the fixed SQLite version
caller, `package.lock` and its exact dependency store. The bundle supplies
`package.linux-native.lock` and four pinned ELF files. The runner extracts the
amd64 section of each lock and uses a cached amd64 Rust Bookworm image, a local
socket and no network. Use the [fixture's Linux native lock](../../linux-sqlite-dynamic/package.linux-native.lock)
to check the four files before staging the bundle.

C0 builds and independently verifies the checked caller first. The checkout
Python helper recovers the known four function entries and six call sites
from that audited fixture, and checks the package lock, bundle lock and
SQLite binary pins against the files. The independent verifier checks the
fourth, source pin. Both compilers build the Truss emitter with its exact
offline dependencies and replay its source checks. Both emit all 131072
image bytes exactly and each complete image passes independent verification
against the checked caller and bundle. The relocation mutation must fail.

The Truss emitter checks that invalid arguments, malformed relocations and
a one-byte overflow of the executable segment leave its entire destination
unchanged. Successful calls preserve a sentinel just beyond the emitted
image. The same runner observes real SQLite, stdout-free application exit
statuses for correct, wrong and missing arguments, and runtime at the exact
64 KiB executable boundary. An additional hand-encoded object calls SQLite
version directly without argc or argv imports and checks the pinned SQLite
3.40.1 release number.

The fixture exercises link and validation behavior from the same checked
machine object and approved dependency and source pins. Independent C0 and
C2 lowering from caller source remains open. The runtime uses amd64
translation on ARM64 and checks the resolved library paths through the pinned
loader.
