import pathlib
import random
import selectors
import socket
import ssl
import struct
import subprocess
import sys
import tempfile
from contextlib import contextmanager

from test_h2 import (
    ACK, AUTHORITY, CANCEL, CONTINUATION, DATA, END_HEADERS, END_STREAM, GOAWAY, HEADERS,
    INITIAL_WINDOW_SIZE, MAX_FRAME, PADDED, PING, PREFACE, PROTOCOL_ERROR, RST_STREAM,
    SETTINGS, WINDOW_UPDATE, Frame, check_route_policy, configure_tls, content_length_block, expect, grant_credit,
    ping, request_block, send, send_request,
)

REFUSED_STREAM = 7
LARGE_BODY_BYTES = 65567
SOURCE_READ_BYTES = 23
INITIAL_CONNECTION_WINDOW = 65535


def status(server):
    with selectors.DefaultSelector() as selector:
        selector.register(server.stdout, selectors.EVENT_READ)
        assert selector.select(8), "HTTP/2 reactor emitted no status"
    return server.stdout.readline()


def silent(peer):
    timeout = peer.gettimeout()
    peer.settimeout(0.075)
    try:
        unexpected = peer.recv(1)
    except TimeoutError:
        return
    finally:
        peer.settimeout(timeout)
    raise AssertionError(("incomplete HTTP/2 input produced a result", unexpected))


def ok(peer, stream, body):
    expect(peer, Frame(HEADERS, END_HEADERS, stream, b"\x88"))
    expect(peer, Frame(DATA, END_STREAM, stream, body))


def raw_get(peer, stream=1):
    send(peer, Frame(HEADERS, END_HEADERS | END_STREAM, stream, request_block(b"/second")))
    ok(peer, stream, b"second\n")


def check_fragmented_request(first, other):
    request = content_length_block(b"/first", 5)
    send(first, Frame(HEADERS, 0, 1, request[:5]))
    silent(first)
    raw_get(other)
    continuation = Frame(CONTINUATION, END_HEADERS, 1, request[5:]).encode()
    first.sendall(continuation[:11])
    # The first channel has both a retained field block and an incomplete frame.
    send(other, Frame(PING, 0, 0, b"headers!"))
    expect(other, Frame(PING, ACK, 0, b"headers!"))
    first.sendall(continuation[11:])
    data = Frame(DATA, PADDED, 1, b"\x02abc\x00\x00").encode()
    first.sendall(data[:4])
    raw_get(other, 3)
    silent(first)
    first.sendall(data[4:11])
    send(other, Frame(PING, 0, 0, b"bodydata"))
    expect(other, Frame(PING, ACK, 0, b"bodydata"))
    first.sendall(data[11:])
    silent(first)
    send(first, Frame(DATA, END_STREAM, 1, b"de"))
    ok(first, 1, b"first\n")


def check_request_lengths(peer):
    send(peer, Frame(HEADERS, END_HEADERS, 3, content_length_block(b"/first", 4)))
    send(peer, Frame(DATA, END_STREAM, 3, b"abc"))
    expect(peer, Frame(RST_STREAM, 0, 3, struct.pack("!I", PROTOCOL_ERROR)))
    send(peer, Frame(HEADERS, END_HEADERS, 5, content_length_block(b"/first", 2)))
    send(peer, Frame(DATA, 0, 5, b"abc"))
    expect(peer, Frame(RST_STREAM, 0, 5, struct.pack("!I", PROTOCOL_ERROR)))
    raw_get(peer, 7)

    send(peer, Frame(HEADERS, END_HEADERS, 9, content_length_block(b"/first", 3)))
    send(peer, Frame(DATA, 0, 9, b"abc"))
    trailer = b"\x00\x09x-trailer\x04done"
    send(peer, Frame(HEADERS, END_STREAM, 9, trailer[:5]))
    send(peer, Frame(CONTINUATION, END_HEADERS, 9, trailer[5:]))
    ok(peer, 9, b"first\n")

    send(peer, Frame(HEADERS, END_HEADERS, 11, request_block(b"/first")))
    # The preceding requests consumed 17 connection octets, including padding and rejected DATA.
    accumulated = struct.pack("!I", MAX_FRAME + 17)
    frame_credit = struct.pack("!I", MAX_FRAME)
    for index in range(4):
        send(peer, Frame(DATA, 0, 11, b"x" * MAX_FRAME))
        expect(peer, Frame(WINDOW_UPDATE, 0, 0, accumulated if index == 0 else frame_credit))
        expect(peer, Frame(WINDOW_UPDATE, 0, 11, frame_credit))
    send(peer, Frame(DATA, END_STREAM, 11, b"!"))
    expect(peer, Frame(RST_STREAM, 0, 11, struct.pack("!I", CANCEL)))
    raw_get(peer, 13)

    # A final DATA turn can queue both a connection credit update and the response.
    send(peer, Frame(HEADERS, END_HEADERS, 15, content_length_block(b"/first", 8192)))
    send(peer, Frame(DATA, END_STREAM, 15, b"x" * 8192))
    expect(peer, Frame(WINDOW_UPDATE, 0, 0, struct.pack("!I", 8193)))
    ok(peer, 15, b"first\n")


def check_stream_limit(peer):
    send(peer, Frame(HEADERS, END_HEADERS, 17, content_length_block(b"/first", 1)))
    send(peer, Frame(HEADERS, END_HEADERS, 19, content_length_block(b"/second", 2)))
    indexed_literal = b"\x40\x07x-scope\x03yes"
    send(peer, Frame(HEADERS, END_HEADERS | END_STREAM, 21, request_block(b"/first") + indexed_literal))
    expect(peer, Frame(RST_STREAM, 0, 21, struct.pack("!I", REFUSED_STREAM)))
    send(peer, Frame(DATA, END_STREAM, 19, b"yz"))
    ok(peer, 19, b"second\n")
    send(peer, Frame(DATA, END_STREAM, 17, b"x"))
    ok(peer, 17, b"first\n")
    # Refusal preserves the HPACK update. Dynamic index 62 references x-scope.
    send(peer, Frame(HEADERS, END_HEADERS | END_STREAM, 23, request_block(b"/second") + b"\xbe"))
    ok(peer, 23, b"second\n")


def check_credit_scheduling(peer, other, other_stream):
    send_request(peer, 1, b"/first")
    expect(peer, Frame(HEADERS, END_HEADERS, 1, b"\x88"))
    send_request(peer, 3, b"/second")
    expect(peer, Frame(HEADERS, END_HEADERS, 3, b"\x88"))
    ping(peer, b"blocked!")
    silent(peer)
    raw_get(other, other_stream)
    grant_credit(peer, 3, b"sec", finished=False)
    ping(peer, b"credit-3")
    grant_credit(peer, 3, b"ond\n")
    silent(peer)
    ping(other, b"other-h2")
    grant_credit(peer, 1, b"first\n")


def check_settings_credit(peer):
    def settings(size):
        return Frame(SETTINGS, 0, 0, struct.pack("!HI", INITIAL_WINDOW_SIZE, size))

    send(peer, settings(2))
    expect(peer, Frame(SETTINGS, ACK, 0))
    send_request(peer, 5, b"/first")
    expect(peer, Frame(HEADERS, END_HEADERS, 5, b"\x88"))
    expect(peer, Frame(DATA, 0, 5, b"fi"))
    # The active stream moves from zero to -2 when the advertised default falls.
    send(peer, settings(0))
    expect(peer, Frame(SETTINGS, ACK, 0))
    send(peer, Frame(WINDOW_UPDATE, 0, 5, struct.pack("!I", 2)))
    ping(peer, b"negative")
    silent(peer)
    send(peer, settings(4))
    expect(peer, Frame(SETTINGS, ACK, 0))
    expect(peer, Frame(DATA, END_STREAM, 5, b"rst\n"))

    send(peer, settings(0))
    expect(peer, Frame(SETTINGS, ACK, 0))
    send_request(peer, 7, b"/first")
    expect(peer, Frame(HEADERS, END_HEADERS, 7, b"\x88"))
    send_request(peer, 9, b"/second")
    expect(peer, Frame(HEADERS, END_HEADERS, 9, b"\x88"))
    send(peer, Frame(WINDOW_UPDATE, 0, 7, bytes(4)))
    expect(peer, Frame(RST_STREAM, 0, 7, struct.pack("!I", PROTOCOL_ERROR)))
    grant_credit(peer, 9, b"second\n")
    send_request(peer, 11, b"/empty")
    expect(peer, Frame(HEADERS, END_HEADERS | END_STREAM, 11, b"\x89"))
    silent(peer)


def expect_large_data(peer, stream, source, start, length, final=True):
    end = start + length
    while start < end:
        next_offset = min(end, start + SOURCE_READ_BYTES)
        payload = source[start:next_offset]
        flags = END_STREAM if final and next_offset == len(source) else 0
        expect(peer, Frame(DATA, flags, stream, payload))
        start = next_offset
    return end


def check_large_credit(peer, other, other_stream, source):
    send_request(peer, 1, b"/large")
    expect(peer, Frame(HEADERS, END_HEADERS, 1, b"\x88"))
    silent(peer)
    send(peer, Frame(WINDOW_UPDATE, 0, 1, struct.pack("!I", 79)))
    seen = expect_large_data(peer, 1, source, 0, 79)
    silent(peer)
    ping(peer, b"strmzero")

    # Both a sibling and a separate TLS peer finish while stream 1 has zero credit.
    send_request(peer, 3, b"/second")
    expect(peer, Frame(HEADERS, END_HEADERS, 3, b"\x88"))
    grant_credit(peer, 3, b"second\n")
    raw_get(other, other_stream)
    silent(peer)

    # Spend exactly all remaining credit in both windows, including the
    # sibling's earlier debit to the connection.
    remaining_connection = INITIAL_CONNECTION_WINDOW - len(b"second\n") - seen
    send(peer, Frame(WINDOW_UPDATE, 0, 1, struct.pack("!I", remaining_connection)))
    seen = expect_large_data(peer, 1, source, seen, remaining_connection)
    silent(peer)
    ping(peer, b"bothzero")
    raw_get(other, other_stream + 2)

    # Either grant alone must leave the source waiting.
    send(peer, Frame(WINDOW_UPDATE, 0, 1, struct.pack("!I", 15)))
    silent(peer)
    send(peer, Frame(WINDOW_UPDATE, 0, 0, struct.pack("!I", 15)))
    seen = expect_large_data(peer, 1, source, seen, 15)
    send(peer, Frame(WINDOW_UPDATE, 0, 0, struct.pack("!I", len(source) - seen)))
    silent(peer)
    send(peer, Frame(WINDOW_UPDATE, 0, 1, struct.pack("!I", len(source) - seen)))
    expect_large_data(peer, 1, source, seen, len(source) - seen)

    head = b"\x02\x04HEAD" + request_block(b"/large")[1:]
    send(peer, Frame(HEADERS, END_HEADERS | END_STREAM, 5, head))
    expect(peer, Frame(HEADERS, END_HEADERS | END_STREAM, 5, b"\x88"))
    silent(peer)

    # Each active stream reads from its own committed file offset.
    for stream in (7, 9):
        send_request(peer, stream, b"/large")
        expect(peer, Frame(HEADERS, END_HEADERS, stream, b"\x88"))
    send(peer, Frame(WINDOW_UPDATE, 0, 0, struct.pack("!I", 17)))
    send(peer, Frame(WINDOW_UPDATE, 0, 7, struct.pack("!I", 4)))
    expect_large_data(peer, 7, source, 0, 4)
    send(peer, Frame(WINDOW_UPDATE, 0, 9, struct.pack("!I", 3)))
    expect_large_data(peer, 9, source, 0, 3)
    silent(peer)
    send(peer, Frame(RST_STREAM, 0, 7, struct.pack("!I", CANCEL)))
    send(peer, Frame(WINDOW_UPDATE, 0, 7, struct.pack("!I", 10)))
    ping(peer, b"resetsrc")
    silent(peer)
    send(peer, Frame(WINDOW_UPDATE, 0, 9, struct.pack("!I", 4)))
    expect_large_data(peer, 9, source, 3, 4)
    send(peer, Frame(RST_STREAM, 0, 9, struct.pack("!I", CANCEL)))


def check_noninterleaving(other, connect):
    block = request_block(b"/first")
    for interleaved in (Frame(PING, 0, 0, b"interlvd"), Frame(CONTINUATION, END_HEADERS, 3, block[5:])):
        with connect() as blocked:
            send(blocked, Frame(HEADERS, END_STREAM, 1, block[:5]))
            send(blocked, interleaved)
            expect(blocked, Frame(GOAWAY, 0, 0, struct.pack("!II", 0, PROTOCOL_ERROR)))
            assert blocked.recv(1) == b""
        send(other, Frame(PING, 0, 0, b"stillh2!"))
        expect(other, Frame(PING, ACK, 0, b"stillh2!"))


@contextmanager
def running_reactor(command, certs, family, endpoint, directory, extent):
    context = configure_tls(ssl.create_default_context(cafile=str(certs / "trusted.pem")))
    args = [*command, certs / "server.pem", certs / "server.key", endpoint, directory]
    if extent is not None:
        args.append(str(extent))
    with subprocess.Popen(args, stdout=subprocess.PIPE, bufsize=0) as server:
        try:
            port = int(status(server))

            @contextmanager
            def connect(initial_window=None):
                with socket.socket(family, socket.SOCK_STREAM) as tcp:
                    tcp.settimeout(6)
                    tcp.connect((endpoint, port))
                    with context.wrap_socket(tcp, server_hostname=AUTHORITY.decode("ascii"),
                                             suppress_ragged_eofs=False) as peer:
                        assert peer.version() == "TLSv1.3"
                        assert peer.selected_alpn_protocol() == "h2"
                        # Send the preface and first frame in separate TLS writes.
                        payload = b"" if initial_window is None else struct.pack("!HI", INITIAL_WINDOW_SIZE, initial_window)
                        settings = Frame(SETTINGS, 0, 0, payload).encode()
                        peer.sendall(PREFACE[:11])
                        peer.sendall(PREFACE[11:] + settings[:5])
                        peer.sendall(settings[5:])
                        expect(peer, Frame(SETTINGS, 0, 0, struct.pack("!HI", 3, 2)))
                        send(peer, Frame(SETTINGS, ACK, 0))
                        expect(peer, Frame(SETTINGS, ACK, 0))
                        yield peer

            yield server, port, connect
            assert server.wait(timeout=5) == 0
        finally:
            if server.poll() is None:
                server.kill()
                server.wait()


def verify(command, certs, go_peer, family, endpoint, directory, source):
    with running_reactor(command, certs, family, endpoint, directory, len(source)) as (server, port, connect):
        with connect() as first:
            partial = Frame(PING, 0, 0, b"12345678").encode()
            first.sendall(partial[:5])
            silent(first)
            if family == socket.AF_INET:
                subprocess.run([go_peer, str(port), certs / "trusted.pem"],
                               env={}, check=True, timeout=8)
            else:
                with connect() as other:
                    raw_get(other)
            silent(first)
            first.sendall(partial[5:11])
            silent(first)
            first.sendall(partial[11:])
            expect(first, Frame(PING, ACK, 0, b"12345678"))

            with connect() as routing:
                check_route_policy(routing, b"missing")
            with connect() as other:
                check_fragmented_request(first, other)
            check_request_lengths(first)
            check_stream_limit(first)
            with connect(initial_window=0) as blocked:
                check_credit_scheduling(blocked, first, 25)
                check_settings_credit(blocked)
            with connect(initial_window=0) as large:
                check_large_credit(large, first, 27, source)
            check_noninterleaving(first, connect)

            # A different peer advertises too many bytes and closes
            # before the reactor consumes any part of its oversized body.
            with connect() as oversized:
                frame_header = (16385).to_bytes(3, "big") + bytes(6)
                oversized.sendall(frame_header)
                assert oversized.recv(1) == b""

            first.sendall(partial[:10])
            silent(first)
            with connect(initial_window=0) as controller:
                send_request(controller, 1, b"/large")
                expect(controller, Frame(HEADERS, END_HEADERS, 1, b"\x88"))
                silent(controller)
                with socket.socket(family, socket.SOCK_STREAM) as pending:
                    pending.settimeout(5)
                    pending.connect((endpoint, port))
                    send(controller, Frame(PING, 0, 0, b"trussEND"))
                    assert status(server) == b"cancelled\n", server.poll()
                    assert first.recv(1) == b""
                    assert controller.recv(1) == b""
    transport = "existing Go peer" if family == socket.AF_INET else "raw h2 peer"
    print(f"{endpoint}: TLS 1.3/h2, {transport} progressed during partial frame, exact PING resumed, "
          "CONTINUATION and padded DATA allowed other-peer progress, exact body and trailer responses, "
          "length and quota resets, HPACK survived stream refusal, two blocked streams finished out of order, "
          "signed SETTINGS credit, exact 65,567-byte file with simultaneous stream and connection waits and source reset, "
          "exact method and path routing, noninterleaving GOAWAY, "
          "oversize rejected, shared wake closed both peers")


def verify_unknown(command, certs, family, endpoint, directory, source):
    with running_reactor(command, certs, family, endpoint, directory, None) as (server, port, connect):
        with connect(initial_window=0) as peer, connect() as other:
            head = b"\x02\x04HEAD" + request_block(b"/large")[1:]
            send(peer, Frame(HEADERS, END_HEADERS | END_STREAM, 1, head))
            expect(peer, Frame(HEADERS, END_HEADERS | END_STREAM, 1, b"\x88"))

            send_request(peer, 3, b"/large")
            expect(peer, Frame(HEADERS, END_HEADERS, 3, b"\x88"))
            if not source:
                expect(peer, Frame(DATA, END_STREAM, 3, b""))
                silent(peer)
            else:
                # Zero stream credit permits one source probe. Both streams
                # retain their respective first byte while the other peer runs.
                send_request(peer, 5, b"/large")
                expect(peer, Frame(HEADERS, END_HEADERS, 5, b"\x88"))
                silent(peer)
                raw_get(other)
                send(peer, Frame(WINDOW_UPDATE, 0, 3, struct.pack("!I", len(source))))
                expect(peer, Frame(DATA, 0, 3, source[:1]))
                expect_large_data(peer, 3, source, 1, len(source) - 1, final=False)

                # Both windows are now zero. The observed EOF closes the
                # stream with exactly one empty DATA frame and no grant.
                expect(peer, Frame(DATA, END_STREAM, 3, b""))
                silent(peer)
                send(peer, Frame(RST_STREAM, 0, 5, struct.pack("!I", CANCEL)))
                send(peer, Frame(WINDOW_UPDATE, 0, 5, struct.pack("!I", 1)))
                send(peer, Frame(WINDOW_UPDATE, 0, 0, struct.pack("!I", 1)))
                ping(peer, b"dropbyte")
                silent(peer)

            # Cancel with a partial input on one peer and, for a nonempty
            # source, a retained probe on the other.
            other.sendall(Frame(PING, 0, 0, b"partial!").encode()[:10])
            silent(other)
            send_request(peer, 7, b"/large")
            expect(peer, Frame(HEADERS, END_HEADERS, 7, b"\x88"))
            if not source:
                expect(peer, Frame(DATA, END_STREAM, 7, b""))
            silent(peer)
            with socket.socket(family, socket.SOCK_STREAM) as pending:
                pending.settimeout(5)
                pending.connect((endpoint, port))
                send(peer, Frame(PING, 0, 0, b"trussEND"))
                assert status(server) == b"cancelled\n", server.poll()
                assert other.recv(1) == b""
                assert peer.recv(1) == b""
    if source:
        print(f"{endpoint}: unknown 65,535-byte source, two prefetched streams, empty final DATA at zero "
              "stream and connection credit, reset discarded its pending byte, shared wake closed both peers")
    else:
        print(f"{endpoint}: empty unknown source sent headers and empty final DATA at zero stream credit")


if __name__ == "__main__":
    certificates = pathlib.Path(sys.argv[1])
    source = random.Random(79218).randbytes(LARGE_BODY_BYTES)
    with tempfile.TemporaryDirectory() as temporary:
        directory = pathlib.Path(temporary).resolve()
        body = directory / "body"
        for family, endpoint in ((socket.AF_INET, "127.0.0.1"), (socket.AF_INET6, "::1")):
            body.write_bytes(source)
            verify(sys.argv[3:], certificates, sys.argv[2], family, endpoint, directory, source)
            for unknown in (source[:INITIAL_CONNECTION_WINDOW], b""):
                body.write_bytes(unknown)
                verify_unknown(sys.argv[3:], certificates, family, endpoint, directory, unknown)
