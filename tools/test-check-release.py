"""Exercise release prerequisite checks before running the full gate."""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parent.parent


class ReleasePrerequisiteTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        root = Path(temporary.name).resolve()
        self.checkout = root / "checkout"
        self.scratch = root / "scratch"
        self.stub_bin = root / "bin"
        for directory in (self.checkout / "tools", self.checkout / "verification",
                          self.scratch, self.stub_bin):
            directory.mkdir(parents=True)

        self.pinned = (ROOT / "verification/lean-toolchain").read_text().strip()
        (self.checkout / "verification/lean-toolchain").write_text(self.pinned + "\n")
        shutil.copyfile(ROOT / "tools/check-release.sh", self.checkout / "tools/check-release.sh")
        (self.checkout / "tools/install-truss.sh").write_text(
            "printf 'Fixture installer ran.\\n' >&2\nexit 73\n"
        )
        self.stub("uname", "case $1 in -s) echo Linux ;; -m) echo x86_64 ;; esac\n")

        self.git("init", "-q", "--template=")
        self.git("add", ".")
        self.git("-c", "user.name=Release Fixture", "-c", "user.email=fixture@example.invalid",
                 "-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null",
                 "commit", "-qm", "Release fixture")

    def git(self, *arguments):
        subprocess.run(["git", *arguments], cwd=self.checkout, check=True, capture_output=True)

    def stub(self, name, body):
        executable = self.stub_bin / name
        executable.write_text("#!/bin/sh\nset -eu\n" + body)
        executable.chmod(0o755)
        return executable

    def lean(self, version):
        return self.stub("lean", "test \"$1\" = --version\ntest -f lean-toolchain\n"
                         f"printf 'Lean (version %s, fixture)\\n' '{version}'\n")

    def run_release(self, lean):
        environment = {**os.environ, "LEAN": str(lean), "TMPDIR": str(self.scratch),
                       "PATH": str(self.stub_bin) + os.pathsep + os.environ["PATH"]}
        return subprocess.run(["sh", "tools/check-release.sh"], cwd=self.checkout, env=environment,
                              capture_output=True, text=True, timeout=15)

    def test_missing_lean_fails_before_install(self):
        missing = self.stub_bin / "missing-lean"
        result = self.run_release(missing)
        self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(str(missing), result.stderr)
        self.assertIn(self.pinned, result.stderr)
        self.assertNotIn("Fixture installer ran.", result.stderr)
        self.assertEqual(list(self.scratch.glob("truss-release.*")), [])

    def test_wrong_lean_version_fails_before_install(self):
        result = self.run_release(self.lean("0.0.0"))
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn(f"Expected Lean {self.pinned}, found Lean (version 0.0.0, fixture).",
                      result.stderr)
        self.assertNotIn("Fixture installer ran.", result.stderr)
        self.assertEqual(list(self.scratch.glob("truss-release.*")), [])

    def test_pinned_lean_version_reaches_installer(self):
        result = self.run_release(self.lean(self.pinned.rsplit(":v", 1)[-1]))
        self.assertEqual(result.returncode, 73, result.stdout + result.stderr)
        self.assertIn("Fixture installer ran.", result.stderr)


if __name__ == "__main__":
    unittest.main()
