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
                        "HayateSwitchHonestSound", "HayateSwitchXofTotal")]
REPLAY = "FormalProof4FHE.HasteBoots.HayateSwitch.Wire.Replay."
THEOREMS = ("verifier_pq", "verifier_double", "support_pq", "support_double",
            "Stream.agrees_fields", "verify_cost", "separate", "key_tags", "main_tags",
            "Honest.recovered", "Honest.sound_pq", "Honest.sound_double", "Honest.full_cost",
            "Access.verify", "Access.accepted_cost", "Honest.collected", "Single.Binding.pq",
            "Single.Extraction.identity", "Single.Extraction.gap", "Single.Packed.fields",
            "Parameters.proper", "Parameters.injective", "Parameters.row_order",
            "Parameters.finishes", "Parameters.uniform", "Sampling.simultaneous",
            "Sampling.draw_total", "Single.Xof.fields", "Single.Xof.sorted",
            "Single.Xof.run_eq", "Single.Xof.accepts_iff", "Single.Xof.incorrect_iff",
            "Single.Xof.binding", "Single.Xof.measured", "Single.Xof.extraction",
            "Single.Xof.fresh_binding", "Single.Xof.fresh_extraction",
            "Parameters.load_iff", "Rust.roundtrip", "Rust.trailing", "Rust.subtract",
            "Rust.reply_order", "Rust.preflight_iff", "Rust.child_root", "Rust.loop_eq",
            "Rust.verify_eq", "Rust.encoded_iff", "Rust.execute_iff", "Rust.accurate_iff",
            "Rust.binding", "Rust.extraction", "Rust.rows_index", "Rust.source_rows",
            "Rust.rows_source", "Rust.decodeAt_spec", "Rust.decode_spec", "Rust.emit_spec",
            "Rust.emits", "Rust.vector_extraction", "Single.Xof.realize_consistent",
            "Single.Xof.realize_unseen", "Single.Xof.realize_later", "Rust.replay_iff",
            "Rust.replay_exists", "Rust.decides", "Rust.no_exhaustion",
            "Single.Xof.complete_after", "Single.Xof.measured_total")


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


AUDIT = ("cargo", "run", "--release", "--locked", "--quiet", "-p", "pcs",
         "--features", "hash-audit", "--example", "hayate_codes", "--")


def fresh_material(rust, tmp):
    path = tmp / "weights.bin"
    run(rust, *AUDIT, "setup", str(path))
    require(path.stat().st_size == 8495104 * 8, "Unexpected weight count")
    data = path.read_bytes()
    attempt = subprocess.run([*AUDIT, "setup", str(path)], cwd=rust, capture_output=True)
    require(attempt.returncode and path.read_bytes() == data, "Setup overwritten")
    # Include an unused-role edit in both directions. Reading a single
    # profile must validate the entire public file.
    bad = tmp / "invalid.bin"
    bad.write_bytes(data)
    for pos, edit, role, why in (
        (0, bytes([255])*8, "rotation", b"noncanonical setup weight"),
        (len(data)-8, bytes([255])*8, "switching", b"noncanonical setup weight"),
        (len(data), b"x", "rotation", b"trailing setup bytes"),
        (len(data)-1, b"", "switching", b"invalid projected setup"),
    ):
        with bad.open("r+b") as f:
            f.seek(pos)
            f.write(edit)
            if not edit:
                f.truncate()
        attempt = subprocess.run([*AUDIT, "recursive", role, str(bad)], cwd=rust, capture_output=True)
        require(attempt.returncode and why in attempt.stderr, f"Setup edit at {pos} went undetected")
        with bad.open("r+b") as f:
            f.seek(pos)
            f.write(data[pos:pos+max(1, len(edit))])
            f.truncate(len(data))
    bad.unlink()
    return path, memoryview(data)


def check_receipts(rust, tmp, role, geometry, direct_size, material, weights):
    terms = []
    for mode, fresh in (("direct", False), ("chunked", False), ("direct", True)):
        path = tmp / f"{role}-{mode}.hpr"
        run(rust, *AUDIT, "receipt", role, mode, str(path), *([str(material)] if fresh else []))
        data = path.read_bytes()
        path.unlink()
        report = replay(data, geometry, role == "rotation", mode == "chunked",
                        weights if fresh else None)
        if (role, mode, fresh) == ("switching", "direct", False):
            reject_edits(data, geometry)
        if mode == "direct" and not fresh:
            require(report.proof_bytes == direct_size, "Audit and default proof sizes differ")
        origin = "fresh" if fresh else "fixture"
        print(f"{role} {mode} {origin} verified {report.hashes} hashes, "
              f"{report.draws} challenge reads, {report.proof_bytes} proof bytes", flush=True)
        if fresh:
            flag = str(role == "rotation").lower()
            terms += [f"example (a : HayateDesign.Setup) : (Parameters.bytes a {flag}).length = "
                      f"{report.setup_bytes} := Parameters.size a {flag}"]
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
    material, weights = fresh_material(rust, tmp)
    terms += [f"example (a : HayateDesign.Setup) : (Parameters.file a).length = {len(weights)} := "
              "Parameters.file_size a"]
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
        size = sum(8 * s["n"] * (s["width"]-1) for s in geometry)
        terms.extend(check_receipts(rust, tmp, role, geometry, summary["proof_bytes"],
                                    material, weights[:size]))
        weights = weights[size:]
    require(not weights, "Unused setup words")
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
          "and six complete verifier receipts. Matched all 8495104 fresh setup weights. "
          "Rejected five altered receipts, four malformed setups and file replacement. "
          "Checked the interactive guarantee and "
          f"the axiom sets of {len(THEOREMS)} verifier theorems.")


if __name__ == "__main__":
    main()
