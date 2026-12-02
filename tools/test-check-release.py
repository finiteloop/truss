"""Exercise check-release prerequisites without building a toolchain."""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]


class CheckReleaseTests(unittest.TestCase):
    def test_lean_prerequisite_is_checked_before_installing(self):
        for lean_status in ("missing", "wrong version", "correct version"):
            with self.subTest(lean=lean_status), tempfile.TemporaryDirectory(prefix="truss-release-test-") as path:
                root = Path(path)
                project = root / "checkout"
                tools = project / "tools"
                tools.mkdir(parents=True)
                shutil.copyfile(ROOT / "tools/check-release.sh", tools / "check-release.sh")
                (tools / "install-truss.sh").write_text(
                    "#!/bin/sh\nprintf 'installer started\\n' > \"$INSTALL_TRACE\"\nexit 73\n"
                )
                verification = project / "verification"
                verification.mkdir()
                (verification / "lean-toolchain").write_text("leanprover/lean4:v4.22.0\n")
                for args in (("init", "-q", "--template="), ("add", "."),
                             ("-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                              "-c", "commit.gpgsign=false", "commit", "-qm", "Release fixture")):
                    subprocess.run(["git", "-C", project, *args], check=True, timeout=10)

                fake_bin = root / "bin"
                fake_bin.mkdir()
                uname = fake_bin / "uname"
                uname.write_text(
                    "#!/bin/sh\ncase $1 in -s) echo Darwin;; -m) echo arm64;; *) exit 2;; esac\n"
                )
                uname.chmod(0o755)
                lean = fake_bin / "lean"
                if lean_status != "missing":
                    version = "4.22.0" if lean_status == "correct version" else "4.21.0"
                    lean.write_text(f"#!/bin/sh\necho 'Lean (version {version}, fixture)'\n")
                    lean.chmod(0o755)
                install_trace = root / "install-trace"
                environment = {**os.environ, "PATH": f"{fake_bin}{os.pathsep}{os.environ['PATH']}",
                               "LEAN": str(lean), "TMPDIR": str(root), "INSTALL_TRACE": str(install_trace)}
                result = subprocess.run(["/bin/sh", tools / "check-release.sh"], env=environment,
                                        capture_output=True, text=True, timeout=20)

                if lean_status == "correct version":
                    self.assertEqual(result.returncode, 73, result.stderr)
                    self.assertTrue(install_trace.is_file())
                else:
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn("Expected Lean", result.stderr)
                    self.assertIn("leanprover/lean4:v4.22.0", result.stderr)
                    self.assertFalse(install_trace.exists())
                    self.assertEqual(list(root.glob("truss-release.*")), [])


if __name__ == "__main__":
    unittest.main()
