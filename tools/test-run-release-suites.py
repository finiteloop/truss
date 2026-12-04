"""Regression tests for the release suite runner."""

import errno
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


RUNNER = Path(__file__).with_name("run-release-suites.py").resolve()


class ReleaseSuiteRunnerTests(unittest.TestCase):
    def test_launch_failure_is_logged_and_stops_other_suites(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            logs = root / "logs"
            missing = root / "missing executable"
            result = subprocess.run(
                [sys.executable, "-B", RUNNER, "--jobs", "2", "--logs", logs,
                 "--suite", "running", sys.executable, "-c", "import time; time.sleep(60)",
                 "--suite", "launch-error", missing,
                 "--suite", "queued", sys.executable, "-c", "raise SystemExit(42)"],
                capture_output=True, text=True, timeout=10,
            )

            self.assertEqual(result.returncode, 1)
            self.assertIn("Suite running cancelled", result.stdout)
            self.assertFalse((logs / "queued.log").exists())
            failed_path = logs / "launch-error.log"
            failure = failed_path.read_text()
            self.assertIn("Suite launch-error could not launch", failure)
            self.assertIn(str(missing), failure)
            self.assertIn(os.strerror(errno.ENOENT), failure)
            self.assertIn(f"Log {failed_path}", result.stderr)


if __name__ == "__main__":
    unittest.main()
