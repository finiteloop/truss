"""Check the checkout formatter's source inventory without running a compiler."""

from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest
from unittest.mock import patch


checkout_sources = runpy.run_path(Path(__file__).with_name("check-truss-format.py"))["checkout_sources"]


class CheckoutSourcesTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)

    def write_files(self, *paths):
        for name in paths:
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("// inventory fixture\n")

    def test_source_archive_preserves_published_and_archived_inputs(self):
        maintained = (
            "compiler/main.truss",
            "library/memory/bytes/tests/package.truss",
            "library/memory/bytes/tests/1.0.0/main.truss",
            "programs/example/packages/test/fixture/1.0.0/module.truss",
        )
        self.write_files(
            *maintained,
            "library/memory/bytes/package.truss",
            "library/memory/bytes/bytes.truss",
            "library/memory/bytes/inline/package.truss",
            "library/memory/bytes/inline/subdir/module.truss",
            "bootstrap/tests/fixtures/compatibility/rc1/example/main.truss",
            "bootstrap/tests/fixtures/radix-fold/legacy-client.truss",
            "compiler/build/main.truss",
            "compiler/packages/truss/memory/bytes/1.0.0/bytes.truss",
            "tools/example.truss.in",
        )
        (self.root / "truss.workspace").write_text(
            "package truss/memory/bytes 1.0.0\n"
            "package truss/memory/bytes/inline 1.0.0\n"
        )
        self.assertEqual(checkout_sources(self.root), sorted(Path(name) for name in maintained))

    def test_inventory_does_not_read_published_source_contents(self):
        self.write_files("compiler/main.truss", "library/memory/bytes/package.truss",
                         "library/memory/bytes/bytes.truss")
        (self.root / "truss.workspace").write_text("package truss/memory/bytes 1.0.0\n")

        with patch.object(Path, "read_bytes", side_effect=AssertionError("published bytes were read")):
            self.assertEqual(checkout_sources(self.root), [Path("compiler/main.truss")])

    def test_git_checkout_checks_present_tracked_and_nonignored_new_files(self):
        def git(*arguments):
            subprocess.run(["git", *arguments], cwd=self.root, check=True, capture_output=True)

        git("init", "-q", "--template=")
        (self.root / ".gitignore").write_text("ignored.truss\n")
        self.write_files("tracked.truss", "deleted.truss", "library/memory/bytes/package.truss",
                         "library/memory/bytes/bytes.truss")
        (self.root / "truss.workspace").write_text("package truss/memory/bytes 1.0.0\n")
        git("add", ".")
        (self.root / "deleted.truss").unlink()
        self.write_files("new source.truss", "ignored.truss")
        self.assertEqual(checkout_sources(self.root), [Path("new source.truss"), Path("tracked.truss")])


if __name__ == "__main__":
    unittest.main()
