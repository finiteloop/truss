"""Check line boundaries between release suite output and runner messages."""

from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


RUNNER = Path(__file__).with_name("run-release-suites.py")


def run(*arguments, **kwargs):
    return subprocess.run([sys.executable, RUNNER, *arguments], capture_output=True, **kwargs)


class RunnerOutputTests(unittest.TestCase):
    def test_unterminated_output_keeps_the_next_status_on_its_own_line(self):
        with tempfile.TemporaryDirectory() as scratch:
            result = run("--jobs", "1", "--logs", scratch,
                         "--suite", "first", sys.executable, "-c", "print('partial', end='')",
                         "--suite", "second", sys.executable, "-c", "print('complete')",
                         "--suite", "third", sys.executable, "-c", "pass", text=True)
            self.assertEqual(Path(scratch, "first.log").read_bytes(), b"partial")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("\npartial\nRunning second\n", result.stdout)
        self.assertIn("\ncomplete\nRunning third\n", result.stdout)
        self.assertNotIn("\ncomplete\n\n", result.stdout)

    def test_unterminated_failure_remains_nonzero(self):
        with tempfile.TemporaryDirectory() as scratch:
            result = run("--jobs", "1", "--logs", scratch, "--suite", "failing", sys.executable, "-c",
                         "import sys; sys.stdout.write('partial'); sys.exit(7)")
            self.assertEqual(Path(scratch, "failing.log").read_bytes(), b"partial")
        self.assertEqual(result.returncode, 7)
        self.assertTrue(result.stdout.endswith(b"\npartial\n"), result.stdout)


if __name__ == "__main__":
    unittest.main()
