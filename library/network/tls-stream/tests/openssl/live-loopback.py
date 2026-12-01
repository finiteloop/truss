"""Run Truss TLS clients against disposable loopback peers."""
from pathlib import Path
import subprocess
import sys


def check_client(binary, peer, directory, endpoint, case):
    label, identity, trust, requested, selected, version, expected, end = case
    accepts_data = "yes" if expected in (0, 28) else "no"
    args = [peer, directory / "server.pem", directory / "server.key",
            str(version), str(selected), accepts_data, end, endpoint]
    with subprocess.Popen(args, env={}, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) as server:
        try:
            port = server.stdout.readline().strip()
            assert port.isdecimal() and 0 < int(port) <= 65535, (label, port)
            command = [binary, port, identity, directory / trust, str(requested), endpoint]
            result = subprocess.run(command, env={}, capture_output=True, timeout=6)
            assert result.returncode == expected, (binary, label, result)
            _, errors = server.communicate(timeout=9)
            assert server.returncode == 0, (binary, label, server.returncode, errors)
        finally:
            if server.poll() is None:
                server.terminate()
    print(f"{Path(binary).name} on {endpoint}: {label}", flush=True)


def main(directory, peer, binaries):
    cases = [
        ("verified TLS 1.3, h2, data and clean close", "fixture.local", "trusted.pem", 2, 2, 13, 0, "close"),
        ("verified TLS 1.3 without ALPN", "fixture.local", "trusted.pem", 0, 0, 13, 0, "close"),
        ("verified TLS 1.3 with HTTP/1.1 ALPN", "fixture.local", "trusted.pem", 1, 1, 13, 0, "close"),
        ("automatic ALPN selected h2", "fixture.local", "trusted.pem", "a2", 2, 13, 0, "close"),
        ("automatic ALPN selected HTTP/1.1", "fixture.local", "trusted.pem", "a1", 1, 13, 0, "close"),
        ("automatic ALPN accepted an absent selection", "fixture.local", "trusted.pem", "a0", 0, 13, 0, "close"),
        ("reported unnotified EOF after data", "fixture.local", "trusted.pem", 2, 2, 13, 28, "truncate"),
        ("rejected wrong trust root", "fixture.local", "wrong.pem", 2, 2, 13, 13, "close"),
        ("rejected wrong DNS name", "wrong.local", "trusted.pem", 2, 2, 13, 12, "close"),
        ("rejected TLS 1.2", "fixture.local", "trusted.pem", 2, 2, 12, 11, "close"),
        ("rejected absent ALPN", "fixture.local", "trusted.pem", 2, 0, 13, 14, "close"),
        ("rejected incompatible ALPN", "fixture.local", "trusted.pem", 2, 1, 13, 14, "close"),
    ]
    for binary in binaries:
        for endpoint in ("127.0.0.1", "::1"):
            for case in cases:
                check_client(binary, peer, directory, endpoint, case)


if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3:])
