import pathlib
import selectors
import socket
import ssl
import subprocess
import sys
from tempfile import TemporaryDirectory


OK = b"HTTP/1.1 200 OK\r\nContent-Length: 1\r\n\r\n"
FINAL = b"HTTP/1.1 200 OK\r\nConnection: close\r\nContent-Length: "
BINARY_SIZE = 65539
BINARY_TAG = b'"fixture-binary-v1"'
BINARY = b"A\0B\nC" + (bytes(range(251)) * 262)[: BINARY_SIZE - 5]


def static_head(status, size, suffix=b""):
    return (b"HTTP/1.1 " + status + b"\r\nConnection: close\r\nContent-Length: " + str(size).encode("ascii")
            + b"\r\nContent-Type: application/octet-stream\r\nETag: " + BINARY_TAG
            + b"\r\nAccept-Ranges: bytes\r\n" + suffix + b"\r\n")


def startup_line(server):
    with selectors.DefaultSelector() as selector:
        selector.register(server.stdout, selectors.EVENT_READ)
        assert selector.select(8), "HTTPS fixture emitted no status"
    return server.stdout.readline()


def expect(peer, expected, *, final=False):
    received = b""
    while len(received) < len(expected):
        chunk = peer.recv(len(expected) - len(received))
        assert chunk, (expected, received)
        received += chunk
    assert received == expected, (expected, received)
    if final:
        assert peer.recv(1) == b"", "unexpected bytes after the response"


def incomplete(peer):
    original = peer.gettimeout()
    peer.settimeout(0.075)
    try:
        unexpected = peer.recv(1)
    except TimeoutError:
        return
    finally:
        peer.settimeout(original)
    raise AssertionError(("incomplete request produced a TLS result", unexpected))


def fragmented_head(connect):
    with connect() as first, connect() as second:
        first.sendall(b"GET /fragment HTTP/1.1\r\nHost: local\r")
        incomplete(first)
        second.sendall(b"GET /alpha HTTP/1.1\r\nHost: local\r\n\r\n"
                       b"GET /beta HTTP/1.1\r\nHost: local\r\nConnection: close\r\n\r\n")
        expect(second, OK + b"A" + FINAL + b"1\r\n\r\nB", final=True)
        incomplete(first)
        first.sendall(b"\n\r\n")
        expect(first, OK + b"F")
        first.sendall(b"HEAD /alpha HTTP/1.1\r\nHost: local\r\nConnection: close\r\n\r\n")
        expect(first, FINAL + b"1\r\n\r\n", final=True)


def routing_policy(connect):
    for method, target, status, length, body in (
        (b"GET", b"/alpha?alternate=/beta", b"200 OK", b"1", b"A"),
        (b"HEAD", b"/alpha?alternate=/beta", b"200 OK", b"1", b""),
        (b"GET", b"/alphax?alternate=/alpha", b"404 Not Found", b"0", b""),
        (b"GET", b"/%61lpha", b"404 Not Found", b"0", b""),
        (b"POST", b"/alpha?alternate=/echo", b"405 Method Not Allowed", b"0", b""),
        (b"get", b"/alpha", b"405 Method Not Allowed", b"0", b""),
        (b"GET", b"/echo", b"405 Method Not Allowed", b"0", b""),
    ):
        with connect() as peer:
            peer.sendall(method + b" " + target + b" HTTP/1.1\r\nHost: local\r\nConnection: close\r\n\r\n")
            expect(peer, b"HTTP/1.1 " + status + b"\r\nConnection: close\r\nContent-Length: " + length
                   + b"\r\n\r\n" + body, final=True)


def fragmented_body(connect):
    with connect() as first, connect() as second:
        first.sendall(b"POST /echo HTTP/1.1\r\nHost: local\r\nContent-Length: 4\r\n\r\nx\0")
        incomplete(first)
        second.sendall(b"GET /alpha HTTP/1.1\r\nHost: local\r\n\r\n"
                       b"POST /echo HTTP/1.1\r\nHost: local\r\nContent-Length: 3\r\n"
                       b"Connection: close\r\n\r\nA\0B")
        expect(second, OK + b"A" + FINAL + b"3\r\n\r\nA\0B", final=True)
        incomplete(first)
        first.sendall(b"yzHEAD /alpha HTTP/1.1\r\nHost: local\r\nConnection: close\r\n\r\n")
        expect(first, b"HTTP/1.1 200 OK\r\nContent-Length: 4\r\n\r\nx\0yz" +
               FINAL + b"1\r\n\r\n", final=True)


def fragmented_chunks(connect):
    with connect() as first, connect() as second:
        first.sendall(b"POST /echo HTTP/1.1\r\nHost: local\r\nTransfer-Encoding: chunked\r\n\r\n3\r")
        incomplete(first)
        first.sendall(b"\na\0")
        incomplete(first)
        second.sendall(b"GET /beta HTTP/1.1\r\nHost: local\r\nConnection: close\r\n\r\n")
        expect(second, FINAL + b"1\r\n\r\nB", final=True)
        first.sendall(b"b\r\n2;note=ok\r\ncD\r\n0\r\nX-Note: keep\r")
        incomplete(first)
        first.sendall(b"\n\r\nGET /alpha HTTP/1.1\r\nHost: local\r\nConnection: close\r\n\r\n")
        expect(first, b"HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\na\0bcD" +
               FINAL + b"1\r\n\r\nA", final=True)


def counted_uploads(connect):
    upload = (bytes(range(251)) * 523)[:131099]
    start = b"POST /ingest HTTP/1.1\r\nHost: local\r\n"
    next_request = b"GET /alpha HTTP/1.1\r\nHost: local\r\nConnection: close\r\n\r\n"
    sibling_request = b"GET /beta HTTP/1.1\r\nHost: local\r\nConnection: close\r\n\r\n"
    receipt = b"HTTP/1.1 200 OK\r\nContent-Length: 9\r\n\r\nstreamed\n"
    with connect() as first, connect() as second:
        first.sendall(start + b"Content-Length: 131099\r")
        incomplete(first)
        first.sendall(b"\n\r\n" + upload[:8192])
        for offset in range(8192, 73728, 4096):
            first.sendall(upload[offset : offset + 4096])
        incomplete(first)
        second.sendall(sibling_request)
        expect(second, FINAL + b"1\r\n\r\nB", final=True)
        for offset in range(73728, 131072, 4096):
            first.sendall(upload[offset : offset + 4096])
        first.sendall(upload[131072:] + next_request)
        expect(first, receipt + FINAL + b"1\r\n\r\nA", final=True)

    with connect() as first, connect() as second:
        first.sendall(start + b"Transfer-Encoding: chunked\r\n\r\n1000\r")
        incomplete(first)
        first.sendall(b"\n" + upload[:9])
        incomplete(first)
        first.sendall(upload[9:4096] + b"\r\n")
        for offset in range(4096, 131072, 4096):
            first.sendall(b"1000\r\n" + upload[offset : offset + 4096] + b"\r\n")
            if offset == 65536:
                second.sendall(sibling_request)
                expect(second, FINAL + b"1\r\n\r\nB", final=True)
        first.sendall(b"1b\r\n" + upload[131072:] + b"\r\n0\r\nX-Note: keep\r")
        incomplete(first)
        first.sendall(b"\n\r\n" + next_request)
        expect(first, receipt + FINAL + b"1\r\n\r\nA", final=True)

    for framing, body, status in (
        (b"Content-Length: 262145", b"", b"413 Content Too Large"),
        (b"Content-Length: 2049", upload[:2048] + bytes([upload[2048] ^ 1]), b"400 Bad Request"),
        (b"Transfer-Encoding: chunked", b"3\r\n\x00\x01\x02\r\n0\r\nContent-Length: 0\r\n\r\n",
         b"400 Bad Request"),
    ):
        with connect() as peer:
            peer.sendall(start + framing + b"\r\n\r\n" + body)
            expect(peer, b"HTTP/1.1 " + status + b"\r\nConnection: close\r\nContent-Length: 0\r\n\r\n",
                   final=True)

    with connect() as second:
        for framing, prefix in (
            (b"Content-Length: 131099", upload[:2048]),
            (b"Transfer-Encoding: chunked", b"800\r\n" + upload[:2048] + b"\r\n0\r\nX-Note:"),
        ):
            with connect() as first:
                first.sendall(start + framing + b"\r\n\r\n" + prefix)
                incomplete(first)
            with connect() as replacement:
                replacement.sendall(start + b"Content-Length: 0\r\nConnection: close\r\n\r\n")
                expect(replacement, FINAL + b"9\r\n\r\nverified\n", final=True)
        second.sendall(sibling_request)
        expect(second, FINAL + b"1\r\n\r\nB", final=True)


def rejected_chunks(connect):
    head = b"POST /echo HTTP/1.1\r\nHost: local\r\n"
    cases = (
        (b"Transfer-Encoding: chunked\r\n\r\n2\r\nab!\r\n", b"400 Bad Request"),
        (b"Transfer-Encoding: chunked\r\n\r\n41\r\n", b"413 Content Too Large"),
        (b"Transfer-Encoding: chunked\r\n\r\n0\r\nContent-Length: 0\r\n\r\n", b"400 Bad Request"),
        (b"Transfer-Encoding: gzip, chunked\r\n\r\n", b"501 Not Implemented"),
    )
    for wire, status in cases:
        with connect() as peer:
            peer.sendall(head + wire)
            expect(peer, b"HTTP/1.1 " + status + b"\r\nConnection: close\r\n"
                         b"Content-Length: 0\r\n\r\n", final=True)


def rejected_framing(connect):
    cases = (
        (b"Content-Length: 65\r\n", b"413 Content Too Large"),
        (b"Content-Length: 1\r\nTransfer-Encoding: chunked\r\n", b"400 Bad Request"),
    )
    for framing, status in cases:
        with connect() as peer:
            peer.sendall(b"POST /echo HTTP/1.1\r\nHost: local\r\n" + framing + b"\r\n")
            expect(peer, b"HTTP/1.1 " + status + b"\r\nConnection: close\r\n"
                         b"Content-Length: 0\r\n\r\n", final=True)


def static_delivery(connect):
    request = b"GET /static/large HTTP/1.1\r\nHost: local\r\n"
    full = static_head(b"200 OK", BINARY_SIZE)
    with connect() as first, connect() as second:
        first.sendall(request + b"\r\n")
        expect(first, full)
        second.sendall(b"GET /alpha HTTP/1.1\r\nHost: local\r\n\r\n" + request
                       + b"Range: bytes=195-960\r\nIf-Range: " + BINARY_TAG + b"\r\n\r\n")
        expect(second, OK + b"A" + static_head(b"206 ", 766, b"Content-Range: bytes 195-960/65539\r\n")
               + BINARY[195:961], final=True)
        expect(first, BINARY, final=True)
    with connect() as peer:
        peer.sendall(b"HEAD /static/large HTTP/1.1\r\nHost: local\r\nRange: bytes=195-960\r\n\r\n")
        expect(peer, full, final=True)
    with connect() as peer:
        peer.sendall(request + b"If-None-Match: W/" + BINARY_TAG + b"\r\n\r\n")
        expect(peer, b"HTTP/1.1 304 Not Modified\r\nConnection: close\r\nETag: " + BINARY_TAG + b"\r\n\r\n",
               final=True)
    with connect() as peer:
        peer.sendall(request + b"Range: bytes=65539-\r\n\r\n")
        expect(peer, b"HTTP/1.1 416 \r\nConnection: close\r\nContent-Length: 0\r\nETag: " + BINARY_TAG
               + b"\r\nAccept-Ranges: bytes\r\nContent-Range: bytes */65539\r\n\r\n", final=True)
    with connect() as peer:
        peer.sendall(request + b"Range: bytes=195-960\r\nIf-Range: \"stale\"\r\n\r\n")
        expect(peer, full + BINARY, final=True)


def cancel(connect, family, endpoint, port, server, *, chunked):
    with connect() as paused, connect() as controller:
        paused.sendall(b"GET /alpha HTTP/1.1\r\nHost: local\r\n\r\n")
        expect(paused, OK + b"A")
        prefix = b"POST /echo HTTP/1.1\r\nHost: local\r\n"
        if chunked:
            paused.sendall(prefix + b"Transfer-Encoding: chunked\r\n\r\n3\r\nx")
        else:
            paused.sendall(prefix + b"Content-Length: 4\r\n\r\nx")
        incomplete(paused)
        with socket.socket(family, socket.SOCK_STREAM) as waiting:
            waiting.settimeout(5)
            waiting.connect((endpoint, port))
            controller.sendall(b"GET /__fixture_cancel HTTP/1.1\r\nHost: local\r\n\r\n")
            assert startup_line(server) == b"cancelled\n"
            assert paused.recv(1) == b""
            assert controller.recv(1) == b""


def verify(command, certs, family, endpoint, *, chunked_cancellation):
    with TemporaryDirectory() as directory:
        source = pathlib.Path(directory).resolve() / "asset.bin"
        source.write_bytes(BINARY)
        verify_source(command, certs, family, endpoint, source, chunked_cancellation=chunked_cancellation)


def verify_source(command, certs, family, endpoint, source, *, chunked_cancellation):
    context = ssl.create_default_context(cafile=str(certs / "trusted.pem"))
    context.minimum_version = ssl.TLSVersion.TLSv1_3
    context.maximum_version = ssl.TLSVersion.TLSv1_3
    context.set_alpn_protocols(["http/1.1"])

    with subprocess.Popen([*command, certs / "server.pem", certs / "server.key", endpoint, source.parent],
                          stdout=subprocess.PIPE, bufsize=0) as server:
        try:
            announcement = startup_line(server)
            assert announcement.strip().isdigit(), ("HTTPS fixture failed to announce a port", announcement, server.poll())
            port = int(announcement)
            # Startup has opened the rooted owner before announcing readiness.
            source.unlink()
            source.write_bytes(b"replacement")

            def connect():
                transport = socket.socket(family, socket.SOCK_STREAM)
                transport.settimeout(5)
                transport.connect((endpoint, port))
                try:
                    peer = context.wrap_socket(transport, server_hostname="fixture.local",
                                               suppress_ragged_eofs=False)
                    assert peer.version() == "TLSv1.3" and peer.selected_alpn_protocol() == "http/1.1"
                    return peer
                except BaseException:
                    transport.close()
                    raise

            if not chunked_cancellation:
                fragmented_head(connect)
                routing_policy(connect)
                fragmented_body(connect)
                fragmented_chunks(connect)
                counted_uploads(connect)
                rejected_framing(connect)
                rejected_chunks(connect)
                static_delivery(connect)
            cancel(connect, family, endpoint, port, server, chunked=chunked_cancellation)
            assert server.wait(timeout=5) == 0
        finally:
            if server.poll() is None:
                server.kill()
                server.wait()
    if chunked_cancellation:
        print(f"{endpoint}: clean TLS wake during a partial chunked body")
    else:
        print(f"{endpoint}: authenticated TLS 1.3 HTTP/1.1, independent fragmented head, fixed and chunked bodies, "
              "exact pipelining and rooted binary body with concurrent range, HEAD and conditional responses, "
              "method and path routing, 131099-byte counted uploads with pipe backpressure, trailer and EOF rejection, "
              "clean close, cancellation during partial fixed body")


if __name__ == "__main__":
    certs = pathlib.Path(sys.argv[1])
    for family, endpoint in ((socket.AF_INET, "127.0.0.1"), (socket.AF_INET6, "::1")):
        verify(sys.argv[2:], certs, family, endpoint, chunked_cancellation=False)
        verify(sys.argv[2:], certs, family, endpoint, chunked_cancellation=True)
