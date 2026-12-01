"""Wire helpers and the Go interoperability peer for the HTTP/2 reactor."""

from dataclasses import dataclass
import os
import shutil
import ssl
import struct
import subprocess

PREFACE = b"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n"
DATA, HEADERS, RST_STREAM, SETTINGS = 0, 1, 3, 4
PING, GOAWAY, WINDOW_UPDATE, CONTINUATION = 6, 7, 8, 9
ACK, END_STREAM, END_HEADERS, PADDED = 1, 1, 4, 8
INITIAL_WINDOW_SIZE = 4
PROTOCOL_ERROR, CANCEL = 1, 8
MAX_FRAME = 16384
AUTHORITY = b"fixture.local"

GO_PEER = r'''package main

import (
    "crypto/tls"
    "crypto/x509"
    "fmt"
    "io"
    "net/http"
    "os"
    "time"
)

func check(port, trust string) error {
    pem, err := os.ReadFile(trust)
    if err != nil {
        return err
    }
    roots := x509.NewCertPool()
    if !roots.AppendCertsFromPEM(pem) {
        return fmt.Errorf("could not read the fixture root")
    }
    transport := &http.Transport{
        ForceAttemptHTTP2: true,
        TLSClientConfig: &tls.Config{
            MinVersion: tls.VersionTLS13,
            MaxVersion: tls.VersionTLS13,
            RootCAs: roots,
            ServerName: "fixture.local",
        },
    }
    defer transport.CloseIdleConnections()
    client := &http.Client{Transport: transport, Timeout: 6 * time.Second}
    request, err := http.NewRequest("GET", "https://127.0.0.1:" + port + "/second", nil)
    if err != nil {
        return err
    }
    request.Host = "fixture.local"
    response, err := client.Do(request)
    if err != nil {
        return err
    }
    defer response.Body.Close()
    if response.ProtoMajor != 2 || response.TLS == nil ||
        response.TLS.Version != tls.VersionTLS13 || response.TLS.NegotiatedProtocol != "h2" {
        return fmt.Errorf("expected TLS 1.3 with h2, received %s", response.Proto)
    }
    body, err := io.ReadAll(io.LimitReader(response.Body, 1024))
    if err != nil {
        return err
    }
    if response.StatusCode != http.StatusOK || string(body) != "second\n" {
        return fmt.Errorf("unexpected response %s %q", response.Status, body)
    }
    return nil
}

func main() {
    if len(os.Args) != 3 {
        fmt.Fprintln(os.Stderr, "expected a loopback port and fixture root")
        os.Exit(2)
    }
    if err := check(os.Args[1], os.Args[2]); err != nil {
        fmt.Fprintln(os.Stderr, err)
        os.Exit(1)
    }
}
'''


@dataclass(frozen=True)
class Frame:
    kind: int
    flags: int
    stream: int
    payload: bytes = b""

    def encode(self):
        return len(self.payload).to_bytes(3, "big") + struct.pack(
            "!BBI", self.kind, self.flags, self.stream
        ) + self.payload


def read_exact(connection, size):
    data = bytearray()
    while len(data) < size:
        chunk = connection.recv(size - len(data))
        if not chunk:
            raise EOFError(f"received {len(data)} of {size} expected HTTP/2 bytes")
        data.extend(chunk)
    return bytes(data)


def read_frame(connection):
    header = read_exact(connection, 9)
    size = int.from_bytes(header[:3], "big")
    assert size <= MAX_FRAME, header
    kind, flags, stream = struct.unpack("!BBI", header[3:])
    return Frame(kind, flags, stream & 0x7FFFFFFF, read_exact(connection, size))


def expect(connection, expected):
    received = read_frame(connection)
    assert received == expected, (received, expected)


def send(connection, frame):
    connection.sendall(frame.encode())


def configure_tls(context):
    context.minimum_version = ssl.TLSVersion.TLSv1_3
    context.maximum_version = ssl.TLSVersion.TLSv1_3
    context.set_alpn_protocols(["h2"])
    return context


def request_block(path):
    # RFC 7541 static table: indexed GET and https, then literal path and authority.
    return b"\x82\x87\x04" + bytes([len(path)]) + path + b"\x01" + bytes([len(AUTHORITY)]) + AUTHORITY


def send_request(connection, stream, path):
    block = request_block(path)
    # Fragment within the literal path value, so decoding a fragment alone fails.
    send(connection, Frame(HEADERS, END_STREAM, stream, block[:6]))
    send(connection, Frame(CONTINUATION, END_HEADERS, stream, block[6:]))


def ping(connection, token):
    send(connection, Frame(PING, 0, 0, token))
    expect(connection, Frame(PING, ACK, 0, token))


def grant_credit(connection, stream, body, finished=True):
    send(connection, Frame(WINDOW_UPDATE, 0, stream, struct.pack("!I", len(body))))
    expect(connection, Frame(DATA, END_STREAM if finished else 0, stream, body))


def check_route_policy(peer, missing):
    path = b"/second?alternate=/first"
    ordinary = request_block(path)
    # The path and authority may arrive before :method. Fragment the path
    # across two frames so the routing input is the validated HPACK value.
    ordered = ordinary[1:] + ordinary[:1]
    send(peer, Frame(HEADERS, END_STREAM, 1, ordered[:6]))
    send(peer, Frame(CONTINUATION, END_HEADERS, 1, ordered[6:]))
    expect(peer, Frame(HEADERS, END_HEADERS, 1, b"\x88"))
    expect(peer, Frame(DATA, END_STREAM, 1, b"second\n"))

    head = b"\x02\x04HEAD" + ordinary[1:]
    send(peer, Frame(HEADERS, END_HEADERS | END_STREAM, 3, head))
    expect(peer, Frame(HEADERS, END_HEADERS | END_STREAM, 3, b"\x88"))

    for stream, target in ((5, b"/secondly?alternate=/second"), (7, b"/%73econd")):
        send_request(peer, stream, target)
        expect(peer, Frame(HEADERS, END_HEADERS, stream, b"\x8d"))
        expect(peer, Frame(DATA, END_STREAM, stream, missing))

    for stream, method, target in (
        (9, b"POST", path), (11, b"get", path), (13, b"OPTIONS", b"*"),
    ):
        block = b"\x02" + bytes([len(method)]) + method + request_block(target)[1:]
        send(peer, Frame(HEADERS, END_HEADERS | END_STREAM, stream, block))
        expect(peer, Frame(HEADERS, END_HEADERS | END_STREAM, stream, b"\x08\x03405"))
    ping(peer, b"routed!!")


def content_length_block(path, size):
    # Literal without indexing, static name index 28 for content-length.
    length = str(size).encode("ascii")
    return request_block(path) + b"\x0f\x0d" + bytes([len(length)]) + length


def build_go_peer(go, directory):
    compiler = shutil.which(go)
    if compiler is None:
        raise SystemExit(f"the HTTP/2 reactor fixture requires the local Go compiler {go}")
    source = directory / "peer.go"
    source.write_text(GO_PEER)
    output = directory / "h2-peer"
    environment = {
        **os.environ, "GOTOOLCHAIN": "local", "GOPROXY": "off", "GOSUMDB": "off",
        "GOENV": "off", "GOWORK": "off", "GO111MODULE": "off", "CGO_ENABLED": "0",
        "GOPATH": str(directory / "gopath"), "GOFLAGS": "",
    }
    subprocess.run([compiler, "build", "-o", output, source], env=environment, check=True, timeout=60)
    return output
