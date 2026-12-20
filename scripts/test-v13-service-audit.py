#!/usr/bin/env python3
"""Exercise the service audit on a small, disposable Lean module."""
from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
CHECKER = runpy.run_path(str(ROOT / "scripts/check-whir-v13-service"))
CHECK = CHECKER["check_dependencies"]


class AuditTest(unittest.TestCase):
    def test_imported_reports(self):
        # The negative control is reachable only through a private helper.
        # No declarations from this fixture enter the service proof.
        source = """import Init
theorem closedProof : True := True.intro
theorem allowedProof : True = True := propext Iff.rfl
axiom testPremise : False
private theorem hidden : False := testPremise
theorem rejectedProof : True := hidden.elim
"""
        with tempfile.TemporaryDirectory(dir=ROOT / "build", prefix="v13-test-") as folder:
            out = Path(folder)
            names = ["closedProof", "allowedProof", "rejectedProof"]
            CHECKER["write_service"](out, source, names)
            path = f"/workspace/build/{out.name}"
            result = subprocess.run(
                [ROOT / "scripts/in-container", "bash", "-euc",
                 'export LEAN_PATH="$1"; '
                 'lean -DwarningAsError=true -DElab.async=false -R "$1" '
                 '-o "$1/ServiceProof.olean" "$1/ServiceProof.lean"; '
                 'lean -DwarningAsError=true -R "$1" "$1/ServiceAudit.lean"',
                 "bash", path], cwd=ROOT, check=True, stdout=subprocess.PIPE, text=True,
            )
        with self.assertRaisesRegex(SystemExit, "rejectedProof.*testPremise"):
            CHECK(names, result.stdout)
        good, sep, _ = result.stdout.partition("'rejectedProof'")
        self.assertTrue(sep)
        CHECK(names[:2], good)
        with self.assertRaisesRegex(SystemExit, "Repeated"):
            CHECK(names[:2], good + good)
        with self.assertRaisesRegex(SystemExit, "coverage"):
            CHECK(names, good)
        with self.assertRaisesRegex(SystemExit, "coverage"):
            CHECK(names[:1], good)

    def test_wrapped_reports(self):
        report = ("'v13_kernel.path' depends on axioms: [propext,\n"
                  " Classical.choice,\n Quot.sound]\n")
        CHECK(["v13_kernel.path"], report)
        with self.assertRaisesRegex(SystemExit, "unexpectedPremise"):
            CHECK(["v13_kernel.path"], report.replace("propext", "unexpectedPremise"))


if __name__ == "__main__":
    unittest.main()
