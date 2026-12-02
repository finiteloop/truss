"""Check startup errors in release suite receipts."""

from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


RUNNER = Path(__file__).with_name("run-release-suites.py")


def run(*arguments, **kwargs):
    return subprocess.run([sys.executable, RUNNER, *arguments], capture_output=True, **kwargs)


class RunnerLaunchTests(unittest.TestCase):
    def test_missing_executable_leaves_attributed_failure_log(self):
        with tempfile.TemporaryDirectory() as scratch:
            logs = Path(scratch) / "logs"
            missing = Path(scratch) / "missing-command"
            result = run("--jobs", "1", "--logs", str(logs), "--suite", "bad-tool", str(missing),
                         "--suite", "later", sys.executable, "-c", "print('not reached')", text=True)
            self.assertEqual(result.returncode, 1)
            self.assertIn("Suite bad-tool could not start", result.stderr)
            receipt = logs / "bad-tool.log"
            self.assertIn(str(receipt), result.stderr)
            self.assertIn("Suite bad-tool could not start", receipt.read_text())
            self.assertIn("missing-command", receipt.read_text())
            self.assertFalse((logs / "later.log").exists())


if __name__ == "__main__":
    unittest.main()
