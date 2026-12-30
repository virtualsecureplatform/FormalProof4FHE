#!/usr/bin/env python3
"""Check the experimental Rust schedule and projection outputs against Lean."""

import argparse
import csv
import io
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from hayate_receipt import Tape, replay

ROOT = Path(__file__).resolve().parents[1]
MODULES = ["FormalProof4FHE.HasteBoots." + name
           for name in ("HayateLateMinimum", "HayateSwitchRoots",
                        "HayateSwitchStream", "HayateSwitchTrace", "HayateSwitchVerifier",
                        "HayateSwitchHonestSound")]
REPLAY = "FormalProof4FHE.HasteBoots.HayateSwitch.Wire.Replay."
THEOREMS = ("verifier_pq", "verifier_double", "support_pq", "support_double",
            "Stream.agrees_fields", "verify_cost", "separate", "key_tags", "main_tags",
            "Honest.recovered", "Honest.sound_pq", "Honest.sound_double", "Honest.full_cost")


def run(cwd, *args):
    return subprocess.run(args, cwd=cwd, check=True, text=True, stdout=subprocess.PIPE).stdout


def rows(output):
    return list(csv.DictReader(io.StringIO(output)))


def require(test, message):
    if not test:
        raise ValueError(message)


def reject_edits(data, geometry):
    """Change one byte at a time in a known-good direct switching run."""
    tape = Tape(data)
    tape.take(10)
    tape.hashed()
    digest = tape.offset - 64
    require(tape.take(1) == b"P", "Missing proof payload")
    size = tape.number()
    start = tape.offset
    require(tape.length() == 1, "Expected one child root")
    root = tape.offset
    tape.take(size - (root - start))
    while tape.data[tape.offset:tape.offset+1] == b"H":
        tape.hashed()
    require(tape.take(1) == b"X", "Missing challenge payload")
    word = tape.offset + 64
    edited = bytearray(data)
    for index, expected in ((9, "wrong receipt header"), (digest, "wrong digest"),
                            (root, "wrong payload on frame 8"), (word, "wrong challenge bytes"),
                            (-1, "missing verifier completion")):
        edited[index] ^= 1
        try:
            replay(edited, geometry, False, False)
        except ValueError as error:
            require(expected in str(error), f"Expected {expected}, got {error}")
        else:
            raise ValueError(f"Receipt edit at {index} went undetected")
        edited[index] ^= 1


def check_receipts(rust, tmp, role, geometry, direct_size):
    terms = []
    for mode in ("direct", "chunked"):
        path = tmp / f"{role}-{mode}.hpr"
        run(rust, "cargo", "run", "--release", "--locked", "--quiet", "-p", "pcs",
            "--features", "hash-audit", "--example", "hayate_codes", "--",
            "receipt", role, mode, str(path))
        data = path.read_bytes()
        path.unlink()
        report = replay(data, geometry, role == "rotation", mode == "chunked")
        if (role, mode) == ("switching", "direct"):
            reject_edits(data, geometry)
        if mode == "direct":
            require(report.proof_bytes == direct_size, "Audit and default proof sizes differ")
        print(f"{role} {mode} verified {report.hashes} hashes, {report.draws} challenge reads, "
              f"{report.proof_bytes} proof bytes", flush=True)
        route = f"({role} (E := HayateGoldSix.K) liveRoots a)"
        terms += [
            f"example (a : HayateDesign.Setup) : labelsFor {route} .{mode} = {report.frames} := by rfl",
            f"example (a : HayateDesign.Setup) : Usage.totalDraws {route} = {report.draws} ∧ "
            f"{report.hashes} ≤ hashCost {route} := by",
            f"  simp only [{role}, hashCost, headerCost, bodyCost, treeCost, Usage.totalDraws, "
            "Route.cost, plan]",
            "  decide +kernel",
        ]
        for stage, (leaves, siblings, calls) in zip(geometry, report.merkle, strict=True):
            depth = stage["n"].bit_length() - 1
            terms.append(f"example : {calls}+1 = 2*{leaves}+{siblings} ∧ "
                         f"{calls} ≤ ({depth}+1)*{leaves} := by decide +kernel")
    return terms


def check_axioms(output):
    for name in THEOREMS:
        full = REPLAY + name
        match = re.search(rf"'{re.escape(full)}' depends on axioms:\s*\[(.*?)\]", output, re.S)
        require(match, f"Missing axiom report for {full}\n{output}")
        axioms = {entry.strip() for entry in match[1].split(",")}
        extra = axioms - {"propext", "Classical.choice", "Quot.sound"}
        require(not extra, f"Unexpected axioms for {full} {extra}")


def statements(query_csv, projection_csv, openings, recursive, rust, tmp):
    # Only parsed integers and fixed identifiers enter generated Lean terms.
    terms = ["import " + module for module in MODULES]
    terms += ["open FormalProof4FHE.HasteBoots HayateQueryOptimum HayateOrbit.Profile",
              "set_option maxHeartbeats 2000000"]
    pending = {(degree, b, mode) for degree in (4, 6) for b in (2, 4, 8)
               for mode in ("base", "refined")}
    for row in rows(query_csv):
        degree, b = int(row["degree"]), int(row["blowup"])
        mode = row["schedule"]
        key = degree, b, mode
        require(key in pending, f"Duplicate or unexpected profile {key}")
        pending.remove(key)
        pq = str(degree == 6).lower()
        fun = "schedule" if mode == "base" else "refined"
        counts = [int(row[f"q{i}"]) for i in range(4)]
        for role, length in (("true", 4), ("false", 3)):
            terms.append(f"example : ({fun} .b{b}_unitCol {pq} {role}).queries = "
                         f"{counts[:length]} := by decide +kernel")
    require(not pending, f"Missing schedules {pending}")
    candidates = rows(projection_csv)
    for bits, opening in openings.items():
        k = 2**bits
        label, *fields = opening.strip().split()
        require(label == "interactive", opening)
        params = {name: int(value) for name, value in (f.split("=") for f in fields)}
        selected = [r for r in candidates if (int(r["k"]), int(r["blowup"]), int(r["degree"]))
                    == (k, 4, 6)]
        require(len(selected) == 1, f"Expected one projection row at k={k}")
        row = selected[0]
        for name in ("width", "folds", "draws", "ood"):
            require(int(row[name]) == params[name], f"{name} disagrees at k={k}")
        require((params["k"], params["n"], params["degree"], params["width"],
                 params["folds"], params["final_elements"]) == (k, 4*k, 6, 8, 3, k),
                f"Unsupported projected experiment {opening}")
        large = str(bits == 18).lower()
        terms.append(f"example : HayateOrbit.Profile.k {large} = {k} ∧ "
                     f"n {large} = {params['n']} ∧ threshold {large} = {int(row['t'])} ∧ "
                     f"agreement {large} = {int(row['agreement'])} := by decide +kernel")
        terms.append(f"example : spots {large} {params['draws']} ∧ "
                     f"¬ spots {large} {params['draws']-1} ∧ ood {large} {params['ood']} ∧ "
                     f"¬ ood {large} {params['ood']-1} := cutoffs {large}")
    terms += ["open HayateSwitch HayateSwitch.Wire.Replay", "set_option maxRecDepth 12000"]
    for offset, count, role in [(0, 2, "switching"), (2, 4, "rotation")]:
        report = recursive[role]
        summary, *stages = report.strip().splitlines()
        require(summary.startswith("recursive ") and len(stages) == count, report)
        summary = {name: int(value) for name, value in
                   (f.split("=") for f in summary.split()[1:])}
        require(summary["stages"] == count, "Wrong number of proof rounds")
        previous = None
        geometry = []
        for j, line in enumerate(stages, offset):
            label, *fields = line.split()
            require(label == "stage", line)
            values = {name: int(value) for name, value in (f.split("=") for f in fields)}
            geometry.append(values)
            width, rows_in = values["width"], values["rows"]
            require(rows_in > 0 and rows_in.bit_count() == 1, line)
            depth = rows_in.bit_length() - 1
            root = values["root"]
            require(0 < root < 2**64 - 2**32 + 1, "Noncanonical Goldilocks root")
            terms.append(f"example : HayateSwitch.liveRoots {j} = ({root} : "
                         f"NativeFields.Goldilocks) := by rfl")
            if previous is None:
                require((summary["k"], summary["rows"]) == (values["k"], rows_in), line)
            else:
                require(previous == values["k"] * rows_in, "Invalid row-major split")
            previous = values["k"]
            terms.append(f"example : let s := HayateDesign.stage {j}; "
                         f"s.K = {values['k']} ∧ s.N = {values['n']} ∧ s.w = {width} ∧ "
                         f"HayateSwitch.depth {j} = {depth} ∧ s.folds = {max(1, depth)} ∧ "
                         f"s.draws = {values['draws']} ∧ "
                         f"s.samples = {values['samples']} := by decide +kernel")
        require(summary["final_elements"] == previous, "Wrong terminal table length")
        terms.extend(check_receipts(rust, tmp, role, geometry, summary["proof_bytes"]))
    terms += ["example : HayateDesign.setupBound (HayateSwitch.Guaranteed HayateSwitch.liveRoots) :=",
              "  HayateSwitch.live_interactive"]
    terms.extend(f"#print axioms {REPLAY}{name}" for name in THEOREMS)
    return "\n".join(terms) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rust", type=Path, default=ROOT.parent / "HasteBoots")
    parser.add_argument("--paper", type=Path, help="also match the two deterministic appendix CSVs")
    args = parser.parse_args()
    rust = args.rust.resolve()
    subprocess.run(["lake", "build", *MODULES], cwd=ROOT, check=True)

    def example(name, *extra):
        return run(rust, "cargo", "run", "--release", "--locked", "-p", "pcs",
                   "--example", name, "--", *extra)

    queries = example("hayate_queries")
    search = run(rust, sys.executable, "tools/hayate_projection.py")
    openings = {b: example("hayate_codes", "open", str(b)) for b in (11, 18)}
    recursive = {role: example("hayate_codes", "recursive", role)
                 for role in ("switching", "rotation")}
    if args.paper:
        for file, actual in (("alternative-queries.csv", queries), ("projection-search.csv", search)):
            require((args.paper / file).read_text() == actual, f"Output changed for {file}")
    with tempfile.TemporaryDirectory() as d:
        path = Path(d) / "CheckAlternatives.lean"
        path.write_text(statements(queries, search, openings, recursive, rust, Path(d)))
        result = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, text=True,
                                stdout=subprocess.PIPE)
        if result.returncode:
            print(result.stdout, file=sys.stderr)
            result.check_returncode()
        check_axioms(result.stdout)
    print("Checked 24 WHIR schedule vectors, two interactive profiles, six recursive stages "
          "and four complete verifier receipts. Rejected five altered receipts. "
          "Checked the interactive guarantee and "
          f"the axiom sets of {len(THEOREMS)} verifier theorems.")


if __name__ == "__main__":
    main()
