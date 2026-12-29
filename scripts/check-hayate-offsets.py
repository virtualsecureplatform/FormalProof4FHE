#!/usr/bin/env python3
"""Extract the native borrow-offset check and compare it with the Lean plan."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend-lib", type=Path, required=True,
                        help="Aeneas Lean library built with this project's Lean toolchain")
    parser.add_argument("--rust-root", type=Path, default=ROOT.parent / "HasteBoots")
    args = parser.parse_args()
    backend = args.backend_lib.resolve().relative_to(ROOT)

    names = runpy.run_path(str(ROOT / "scripts/extract-hasteboots-sampler"))["TOOLS"]
    tools = ROOT / "build/aeneas-release"
    for name, expected in names.items():
        digest = hashlib.sha256((tools / name).read_bytes()).hexdigest()
        if digest != expected:
            raise RuntimeError(f"unexpected extraction tool {name}")

    source = (args.rust_root / "vfhe/examples/native_whir_pbs_benchmark/public.rs").read_text()
    functions = re.findall(r"^fn borrow_offsets\(.*?^\}", source, re.MULTILINE | re.DOTALL)
    if len(functions) != 1:
        raise RuntimeError("cannot locate the exact Rust offset function")

    out = Path(tempfile.mkdtemp(prefix="hayate-offsets-", dir=ROOT / "build"))
    print(f"Extraction and proof logs in {out}", flush=True)
    (out / "offsets.rs").write_text(functions[0] + "\n")
    ir = out / "offsets.llbc"

    def run(command, log):
        with (out / log).open("w") as stream:
            subprocess.run(command, cwd=ROOT, stdout=stream, stderr=subprocess.STDOUT, check=True)

    run([tools / "charon", "rustc", "--preset=aeneas", "--dest-file", ir, "--",
         "--crate-type=lib", "--edition=2024", "--crate-name=hayate_offsets", out / "offsets.rs"],
        "charon.log")
    if json.loads(ir.read_text()).get("has_errors") is not False:
        raise RuntimeError("incomplete Rust extraction")
    run([tools / "aeneas", "-backend", "lean", "-dest", out, "-abort-on-error", ir],
        "aeneas.log")

    generated = (out / "Offsets.lean").read_text()
    imports = ["Aeneas.Std.Scalar.Notations",
               "Aeneas.Std.Scalar.Ops.Add", "Aeneas.Std.Scalar.Ops.Sub", "Aeneas.Std.Scalar.Ops.Mul",
               "Aeneas.Tactic.RustAttributes", "FormalProof4FHE.HasteBoots.HayateFixtureOrder"]
    if (generated.count("import Aeneas\n") != 1 or
            re.search(r"\b(axiom|opaque|sorry|sorryAx|admit|native_decide)\b", generated)):
        raise RuntimeError("unexpected generated Lean program")
    generated = generated.replace("import Aeneas\n", "".join(f"import {name}\n" for name in imports))
    proof = (ROOT / "interop/aeneas/hayate-offsets/Proof.lean.in").read_text()
    checked = out / "Checked.lean"
    checked.write_text(generated + "\n" + proof)
    run([ROOT / "scripts/in-container", "bash", "-euc",
         'project=$(lake env printenv LEAN_PATH); '
         'LEAN_PATH="$1:$project" lean -DwarningAsError=true "$2"',
         "_", "/workspace/" + backend.as_posix(), "/workspace/" + checked.relative_to(ROOT).as_posix()],
        "lean.log")
    log = (out / "lean.log").read_text()
    for theorem in ("six", "four", "matches"):
        allowed = re.search(rf"'hayate_offsets\.{theorem}' depends on axioms: \[([^\]]*)\]", log)
        if allowed is not None and {part.strip() for part in allowed[1].split(",")} <= {
                "propext", "Classical.choice", "Quot.sound"
        }:
            continue
        if f"'hayate_offsets.{theorem}' does not depend on any axioms" not in log:
            raise RuntimeError(f"axiom check failed for {theorem}")
    print(log, end="")


if __name__ == "__main__":
    main()
