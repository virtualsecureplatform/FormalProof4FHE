#!/usr/bin/env python3
"""Check the experimental Rust schedule and projection outputs against Lean."""

import argparse
import csv
import io
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
MODULES = ["FormalProof4FHE.HasteBoots." + name
           for name in ("HayateLateMinimum", "HayateSwitchRoots",
                        "HayateSwitchGoldWire", "HayateSwitchReads")]


def run(cwd, *args):
    return subprocess.run(args, cwd=cwd, check=True, text=True, stdout=subprocess.PIPE).stdout


def rows(output):
    return list(csv.DictReader(io.StringIO(output)))


def require(test, message):
    if not test:
        raise ValueError(message)


def statements(query_csv, projection_csv, openings, recursive):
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
    for offset, count, report in [(0, 2, recursive["switching"]), (2, 4, recursive["rotation"])]:
        summary, *stages = report.strip().splitlines()
        require(summary.startswith("recursive ") and len(stages) == count, report)
        summary = {name: int(value) for name, value in
                   (f.split("=") for f in summary.split()[1:])}
        require(summary["stages"] == count, "Wrong number of proof rounds")
        previous = None
        for j, line in enumerate(stages, offset):
            label, *fields = line.split()
            require(label == "stage", line)
            values = {name: int(value) for name, value in (f.split("=") for f in fields)}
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
    terms += ["example : HayateDesign.setupBound (HayateSwitch.Guaranteed HayateSwitch.liveRoots) :=",
              "  HayateSwitch.live_interactive"]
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
        path.write_text(statements(queries, search, openings, recursive))
        subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, check=True)
    print("Checked 24 WHIR schedule vectors, two interactive profiles, six recursive stages "
          "and the interactive guarantee at the six live Rust roots.")


if __name__ == "__main__":
    main()
