"""Check release runner help and separator handling."""

from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


RUNNER = Path(__file__).with_name("run-release-suites.py")


def run(*arguments, **kwargs):
    return subprocess.run([sys.executable, RUNNER, *arguments], capture_output=True, **kwargs)


class RunnerHelpTests(unittest.TestCase):
    def test_help_without_suites_succeeds(self):
        for option in ("-h", "--help"):
            with self.subTest(option=option):
                result = run(option, text=True)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("Run independent release-suite commands", result.stdout)
                self.assertIn("--logs", result.stdout)

    def test_missing_suite_with_global_options_remains_an_error(self):
        with tempfile.TemporaryDirectory() as scratch:
            result = run("--jobs", "1", "--logs", scratch, text=True)
        self.assertEqual(result.returncode, 2)
        self.assertIn("at least one --suite is required", result.stderr)

    def test_child_help_option_is_forwarded(self):
        with tempfile.TemporaryDirectory() as scratch:
            result = run("--jobs", "1", "--logs", scratch, "--suite", "child",
                         sys.executable, "-c", "import sys; print(sys.argv[1])", "--help", text=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("\n--help\n", result.stdout)


if __name__ == "__main__":
    unittest.main()
