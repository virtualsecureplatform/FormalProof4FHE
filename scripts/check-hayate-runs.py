#!/usr/bin/env python3
"""Run the instrumented native benchmark against a HayatePlan --suite export.

The matrix uses independent invocations of a release binary compiled with
the transcript-audit feature. All logs and exported public fixtures remain
in the new output directory for the Lean statement checks.
"""

import argparse
import os
import re
import subprocess
from concurrent.futures import ThreadPoolExecutor
from itertools import product
from pathlib import Path

BLOWUPS = (2, 4, 8)
GATES = (1, 2, 3)
LAYOUTS = ("16", "17", "wired")


def load_suite(suite, out):
    """Extract only the plans that will be executed."""
    plans = {}
    with suite.open(encoding="utf8") as source:
        for line in source:
            if line.strip() == "--parameters--":
                break
            marker, version, blowup, gates = line.split()
            if marker != "layout":
                raise ValueError("invalid plan header")
            key = (version, int(blowup), int(gates))
            draws = []
            for line in source:
                if line.strip() == ".":
                    break
                if key[2] in GATES:
                    draws.append(line)
            else:
                raise ValueError(f"unfinished plan {key}")
            if key[2] in GATES:
                path = out / f"plan-{version}-{blowup}-{gates}.txt"
                path.write_text("".join(draws), encoding="utf8")
                plans[key] = path, len(draws)
        if set(plans) != set(product(("16", "17"), BLOWUPS, GATES)):
            raise ValueError("missing or unexpected schedule")
        sizes = {}
        for blowup in BLOWUPS:
            sizes[blowup] = max(len(bytes(map(int, next(source).split()))) for _ in range(8))
        if next(source).strip() != "--parents--":
            raise ValueError("invalid parameter block")
    return plans, sizes


def check(log, mode, gates, blowup, plan_size, longest):
    """Reconcile the separate reader, hash and setup counts."""
    def numbers(pattern):
        rows = re.findall("^audit " + pattern, log, re.MULTILINE)
        if len(rows) != 1:
            raise ValueError(f"expected one report matching {pattern!r}")
        return tuple(map(int, rows[0]))

    for text in ("audit child streams=4 ", "audit checked prover messages=",
                 "authenticated_positions=", "proof_size=",
                 f"audit checked parent statements={gates} and both Mult-GKR proofs"):
        if text not in log:
            raise ValueError(f"missing {text!r}")

    ordered, retries = numbers(r"checked ordered verifier requests=(\d+) reciprocal_retries=(\d+)")
    receipts, checkpoints = numbers(r"linked_field_receipts=(\d+) checkpoints=(\d+)")
    readers, fields, byte_reads, hashes = numbers(
        r"verifier readers=(\d+) field_requests=(\d+) byte_requests=(\d+).* observed_pcs_hashes=(\d+)"
    )
    calls, total, charged = numbers(
        r"observed_calls=(\d+) max_transcript_bytes=\d+ including_setup=(\d+) charged=(\d+)"
    )
    # The four child identity declarations request zero coefficients.
    if fields + byte_reads != ordered + 4 + retries:
        raise ValueError("ordered requests disagree with the reader totals")
    if fields != receipts or readers != fields + byte_reads + receipts + checkpoints:
        raise ValueError("field receipts or checkpoints missing")

    setup = reserve = 0
    if mode == "pq":
        if (plan_size != ordered + 4 or
                f"audit matched Lean plan entries={plan_size}\n" not in log):
            raise ValueError("plan length mismatch")
        setup, params, trees, width = numbers(
            r"preprocessing hash_calls=(\d+) parameters=(\d+) tree_and_slots=(\d+) max_input=(\d+)"
        )
        expected = 2 * blowup * ((1 << 18) + (1 << 11)) - 2 + 16 + 13
        if trees != expected or setup != trees + params or width != longest:
            raise ValueError("unexpected setup work or input size")
        reserve = max(0, 8 - params)
    if calls != readers + hashes or total != calls + setup:
        raise ValueError("missing verifier calls")
    if charged != total + reserve or charged > (1 << 40):
        raise ValueError("invalid call budget")
    return charged


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", type=Path)
    parser.add_argument("binary", type=Path)
    parser.add_argument("output", type=Path, help="new directory for plans, logs and .bin fixtures")
    parser.add_argument("--classical", action="store_true", help="also run the C128 regressions")
    parser.add_argument("--execution", action="store_true",
                        help="export and check the observed PQ128 execution journals")
    parser.add_argument("--jobs", default=1, type=int, help="simultaneous benchmark processes")
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir()
    plans, sizes = load_suite(args.suite, out)

    def run(case):
        mode, variant, blowup, gates = case
        name = f"{mode}-{variant}-{blowup}-{gates}"
        version = "17" if variant == "wired" else variant
        path, entries = plans[version, blowup, gates]
        cmd = [args.binary.resolve(), f"--v{version}", "--no-pow", "--batchfold",
               "--batch", str(gates), "--blowup", str(blowup)]
        if variant == "wired":
            cmd.append("--wired")
        env = {k: v for k, v in os.environ.items() if not k.startswith("HAYATE_AUDIT_")}
        fixture = out / (name + ".bin")
        execution = out / (name + ".execution")
        if mode == "pq":
            cmd.append("--pq128")
            env.update(HAYATE_AUDIT_PLAN=str(path), HAYATE_AUDIT_PUBLIC=str(fixture))
            if args.execution:
                env["HAYATE_AUDIT_EXECUTION"] = str(execution)
        log = out / (name + ".log")
        try:
            with log.open("x") as stream:
                subprocess.run(cmd, stdout=stream, stderr=subprocess.STDOUT, env=env, check=True)
            charged = check(log.read_text(), mode, gates, blowup, entries, sizes[blowup])
            if mode == "pq" and not fixture.stat().st_size:
                raise ValueError("empty public fixture")
            if mode == "pq" and args.execution:
                if not execution.stat().st_size:
                    raise ValueError("empty execution journal")
                if variant == "wired" and not Path(str(execution) + ".wires").stat().st_size:
                    raise ValueError("empty wired journal")
        except (OSError, ValueError, subprocess.CalledProcessError) as exc:
            raise RuntimeError(f"{name} failed, see {log}") from exc
        print(f"{name} passed ({charged} charged calls)", flush=True)

    modes = ("pq", "c") if args.classical else ("pq",)
    cases = list(product(modes, LAYOUTS, BLOWUPS, GATES))
    with ThreadPoolExecutor(args.jobs) as pool:
        list(pool.map(run, cases))
    print(f"Passed all {len(cases)} native runs.", flush=True)
    if args.execution:
        root = Path(__file__).resolve().parent.parent
        journals = sorted(out.glob("*.execution"))
        if len(journals) != len(LAYOUTS) * len(BLOWUPS) * len(GATES):
            raise ValueError("missing PQ128 execution journals")
        check_journal = ["scripts/in-container", "lake", "env", "lean", "-s65536", "--run",
                         "scripts/HayateExecution.lean"]
        wired = sorted(out.glob("pq-wired-*.execution"))
        subprocess.run([*check_journal, *(path for path in journals if path not in wired)],
                       cwd=root, check=True)
        subprocess.run([*check_journal, "--wired", *wired], cwd=root, check=True)
    else:
        print("Check the PQ128 fixtures with HayateStatements.lean.")


if __name__ == "__main__":
    main()
