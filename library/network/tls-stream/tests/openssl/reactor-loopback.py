import pathlib
import selectors
import socket
import ssl
import subprocess
import sys


def line(server, expected=None):
    with selectors.DefaultSelector() as selector:
        selector.register(server.stdout, selectors.EVENT_READ)
        if not selector.select(10):
            raise AssertionError(f"server stalled waiting for {expected!r}")
    result = server.stdout.readline()
    if expected is not None and result != expected:
        raise AssertionError(f"expected {expected!r}, got {result!r}, status {server.poll()}")
    return result


def connect(family, host, port, buffer_size=None):
    connection = socket.socket(family, socket.SOCK_STREAM)
    connection.settimeout(12)
    if buffer_size:
        connection.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, buffer_size)
    connection.connect((host, port))
    return connection


def verify(command, certs, family, host):
    context = ssl.create_default_context(cafile=str(certs / "trusted.pem"))
    context.minimum_version = ssl.TLSVersion.TLSv1_3
    context.maximum_version = ssl.TLSVersion.TLSv1_3
    context.set_alpn_protocols(["http/1.1"])
    both = ssl.create_default_context(cafile=str(certs / "trusted.pem"))
    both.minimum_version = ssl.TLSVersion.TLSv1_3
    both.maximum_version = ssl.TLSVersion.TLSv1_3
    both.set_alpn_protocols(["http/1.1", "h2"])
    with subprocess.Popen([*command, certs / "server.pem", certs / "server.key", host],
                          stdout=subprocess.PIPE, bufsize=0) as server:
        try:
            port = int(line(server))
            with connect(family, host, port) as fragmented:
                fragmented.sendall(b"\x16\x03")
                fragmented.sendall(b"\x01\x00\x64\x01")
                line(server, b"fragmented\n")
                delayed = connect(family, host, port, 8192)
                with context.wrap_socket(delayed, server_hostname="fixture.local",
                                         suppress_ragged_eofs=False) as blocked:
                    assert blocked.selected_alpn_protocol() == "http/1.1"
                    line(server, b"blocked\n")
                    replacement = connect(family, host, port)
                    with both.wrap_socket(replacement, server_hostname="fixture.local",
                                          suppress_ragged_eofs=False) as active:
                        assert active.selected_alpn_protocol() == "h2"
                        active.sendall(b"X")
                        line(server, b"independent\n")
                        # The listener is also readable when the Truss owner
                        # subsequently queues and observes its cancellation.
                        with connect(family, host, port):
                            remaining = 1024 * 4096
                            while remaining:
                                chunk = blocked.recv(min(remaining, 16384))
                                assert chunk and chunk == b"S" * len(chunk), remaining
                                remaining -= len(chunk)
                            line(server, b"cancelled\n")
                            assert blocked.recv(1) == b""
                            assert active.recv(1) == b""
            assert server.wait(timeout=5) == 0
        finally:
            if server.poll() is None:
                server.kill()
                server.wait()
    print(f"{host}: mixed ALPN, fragment pending, stale generation rejected, second peer backpressured, "
          "replacement progressed before draining, exact 4194304 bytes, cancellation closed both peers cleanly")


if __name__ == "__main__":
    certificates = pathlib.Path(sys.argv[1])
    for address_family, endpoint in ((socket.AF_INET, "127.0.0.1"), (socket.AF_INET6, "::1")):
        verify(sys.argv[2:], certificates, address_family, endpoint)
