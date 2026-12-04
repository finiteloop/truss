"""Run independent release-suite commands with bounded concurrency."""

import argparse
from collections import deque
from dataclasses import dataclass
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import time


@dataclass
class Suite:
    name: str
    process: subprocess.Popen
    log: Path
    started: float

    def report(self, status):
        elapsed = time.monotonic() - self.started
        print(f"Suite {self.name} {status} in {elapsed:.2f}s", flush=True)
        with self.log.open("rb") as output:
            shutil.copyfileobj(output, sys.stdout.buffer)
        sys.stdout.buffer.flush()


def run(suites, jobs, logs):
    logs.mkdir(parents=True, exist_ok=True)
    pending = deque(suites)
    active = []
    interrupted = 0

    def interrupt(signum, _frame):
        nonlocal interrupted
        interrupted = signum

    for signum in (signal.SIGHUP, signal.SIGINT, signal.SIGTERM):
        signal.signal(signum, interrupt)

    try:
        while pending or active:
            while pending and len(active) < jobs and not interrupted:
                name, command = pending.popleft()
                path = logs / f"{name}.log"
                started = time.monotonic()
                print(f"Running {name}", flush=True)
                # Groups include the compilers and executables launched by the
                # test script so a failed batch can cancel the complete suite.
                with path.open("wb") as output:
                    try:
                        process = subprocess.Popen(command, stdout=output, stderr=subprocess.STDOUT,
                                                   start_new_session=True)
                    except OSError as error:
                        reason = error.strerror or str(error)
                        message = f"Suite {name} could not launch {command[0]!r} ({reason})"
                        output.write((message + "\n").encode(errors="backslashreplace"))
                        print(f"{message}. Log {path}", file=sys.stderr)
                        return 1
                active.append(Suite(name, process, path, started))
            if interrupted:
                return 128 + interrupted

            completed = False
            for suite in list(active):
                status = suite.process.poll()
                if status is None:
                    continue
                completed = True
                if status:
                    suite.report(f"failed (exit {status})")
                    return status if status > 0 else 128 - status
                active.remove(suite)
                suite.report("passed")
            if active and not completed:
                time.sleep(0.05)
        return 0
    finally:
        for suite in active:
            try:
                os.killpg(suite.process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
        for suite in active:
            if suite.process.wait() == -signal.SIGKILL:
                elapsed = time.monotonic() - suite.started
                print(f"Suite {suite.name} cancelled after {elapsed:.2f}s. Log {suite.log}",
                      flush=True)


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, usage="%(prog)s --jobs N --logs DIR --suite NAME COMMAND ...",
    )
    parser.add_argument("--jobs", type=int, required=True)
    parser.add_argument("--logs", type=Path, required=True)
    suites = []
    options = sys.argv[1:]
    if "--suite" not in options:
        parser.error("at least one --suite is required")
    split = options.index("--suite")
    arguments = parser.parse_args(options[:split])
    if arguments.jobs < 1:
        parser.error("--jobs must be positive")

    names = set()
    commands = options[split + 1:]
    while commands:
        end = commands.index("--suite") if "--suite" in commands else len(commands)
        entry = commands[:end]
        commands = commands[end + 1:]
        if len(entry) < 2 or not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_-]*", entry[0]):
            parser.error("each --suite needs a name and command")
        name, *command = entry
        if name in names:
            parser.error(f"duplicate suite name {name}")
        names.add(name)
        suites.append((name, command))
    if options[-1] == "--suite":
        parser.error("each --suite needs a name and command")
    try:
        return run(suites, arguments.jobs, arguments.logs)
    except OSError as error:
        print(f"release suite runner: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
