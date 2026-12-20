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
    def test_grouping(self):
        group = CHECKER["group_templates"]
        boundary = CHECKER["SERVICE_BOUNDARY"]
        sections = ["one\n", "two", "three\nfour", "five", "six\n"]
        joined = group(iter(sections), limit=3)
        self.assertEqual(joined.split(boundary), ["one\n\ntwo", "three\nfour\nfive", "six\n"])
        self.assertEqual(joined.replace(boundary, "\n"), "\n".join(sections))
        with self.assertRaisesRegex(SystemExit, "boundary"):
            group([boundary])

    def test_imported_reports(self):
        # The negative control is reachable only through a private helper.
        # No declarations from this fixture enter the service proof.
        source = CHECKER["group_templates"](["""import Init
theorem closedProof : True := True.intro
theorem allowedProof : True = True := propext Iff.rfl
axiom testPremise : False
private theorem hidden : False := testPremise
private theorem earlier : True := True.intro
""", """
theorem keptProof : True := earlier
theorem rejectedProof : True := hidden.elim
"""], limit=1)
        with tempfile.TemporaryDirectory(dir=ROOT / "build", prefix="v13-test-") as folder:
            out = Path(folder)
            names = ["closedProof", "allowedProof", "keptProof", "rejectedProof"]
            CHECKER["write_service"](out, source, names)
            path = f"/workspace/build/{out.name}"
            result = subprocess.run(
                [ROOT / "scripts/in-container", "bash", "-euc",
                 'export LEAN_PATH="$1"; '
                 'lean -DwarningAsError=true -DElab.async=false -R "$1" '
                 '-o "$1/ServiceProof.olean" "$1/ServiceProof.lean"; '
                 'lean -DwarningAsError=true -R "$1" "$1/ServiceAudit.lean" > "$1/standard.txt"; '
                 'mv "$1/ServiceProof.olean" "$1/standard.olean"; '
                 'lean -DwarningAsError=true --run scripts/CheckV13Service.lean '
                 '  "$1/ServiceProof.lean" "$1/ServiceProof.olean"; '
                 '"$(lean --print-prefix)/bin/leanchecker" -v ServiceProof >&2; '
                 'lean -DwarningAsError=true -R "$1" "$1/ServiceAudit.lean"',
                 "bash", path], cwd=ROOT, check=True, stdout=subprocess.PIPE, text=True,
            )
            self.assertEqual(result.stdout, (out / "standard.txt").read_text())
            existing = (out / "ServiceProof.olean").read_bytes()
            again = subprocess.run(
                [ROOT / "scripts/in-container", "lean", "--run", "scripts/CheckV13Service.lean",
                 f"{path}/ServiceProof.lean", f"{path}/ServiceProof.olean"],
                cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
            )
            self.assertNotEqual(again.returncode, 0)
            self.assertIn("output already exists", again.stdout)
            self.assertEqual(existing, (out / "ServiceProof.olean").read_bytes())
        with self.assertRaisesRegex(SystemExit, "rejectedProof.*testPremise"):
            CHECK(names, result.stdout)
        good, sep, _ = result.stdout.partition("'rejectedProof'")
        self.assertTrue(sep)
        CHECK(names[:-1], good)
        with self.assertRaisesRegex(SystemExit, "Repeated"):
            CHECK(names[:-1], good + good)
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

    def test_failed_group_produces_no_module(self):
        for body, line, diagnostic in (
            ("theorem broken : False := True.intro", 4, "type mismatch"),
            ("set_option linter.unusedVariables true\ndef unused (x : Nat) := 0", 5,
             "not explicitly referenced"),
        ):
            with self.subTest(body=body), tempfile.TemporaryDirectory(
                dir=ROOT / "build", prefix="v13-test-"
            ) as folder:
                out = Path(folder)
                source = CHECKER["group_templates"](
                    ["import Init\n", body, "theorem later : True := True.intro"], limit=1
                )
                CHECKER["write_service"](out, source, ["later"])
                path = f"/workspace/build/{out.name}"
                result = subprocess.run(
                    [ROOT / "scripts/in-container", "lean", "-DwarningAsError=true", "--run",
                     "scripts/CheckV13Service.lean", f"{path}/ServiceProof.lean",
                     f"{path}/ServiceProof.olean"], cwd=ROOT, stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT, text=True,
                )
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(f"ServiceProof.lean:{line}:", result.stdout)
                self.assertIn(diagnostic, result.stdout.lower())
                self.assertFalse((out / "ServiceProof.olean").exists())


if __name__ == "__main__":
    unittest.main()
