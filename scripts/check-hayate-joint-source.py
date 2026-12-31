#!/usr/bin/env python3
"""Extract the release projected PBS verifier, rooted at verify_deferred.

This is a separate call graph from the hayate_codes example. Keep the
declaration numbers used by the Lean machine, including concrete closure
entries and the type table. The inventory is a drift check, not a proof of
the foreign calls.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from hayate_rust import ullbc
from hayate_rust.project import Crate, Function, path, reachable, rebase_types, require


ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "FormalProof4FHE/HasteBoots"
ENTRY = "crate::matrix_weighted::whir::batchfold::projected::_::verify_deferred"
CODE = "pcs::projected::joint::"
DEFERRED = "pcs::matrix_weighted::whir::batchfold::projected::"
BODIES = {
    "CodeBodies": {
        39: ("verify", "impl::verify"),
        167: ("transcript", "impl::transcript"),
        188: ("combine", "combine_openings"),
        355: ("authenticateGroup", "impl::verify::impl::call"),
        358: ("checkCoordinate", "impl::verify::impl::call"),
        636: ("coefficient", "combine_openings::impl::call_mut"),
    },
    "DeferredBodies": {
        0: ("verifyDeferred", "impl::verify_deferred"),
        1: ("beginDeferred", "impl::begin"),
        11: ("resolve", "impl::resolve"),
        36: ("seed", "seed"),
        42: ("finish", "finish"),
        44: ("addCount", "impl::verify_deferred::impl::call_mut"),
        46: ("sliceTargets", "impl::verify_deferred::impl::call_mut"),
        217: ("physicalCount", "impl::begin::impl::call_mut"),
        219: ("rootAt", "impl::begin::impl::call_mut"),
        251: ("resolveGroup", "impl::resolve::impl::call_mut"),
        465: ("groupDigest", "group_digest"),
        470: ("slotDigest", "slot_digest"),
        696: ("digest", "digest"),
    },
    "ResolverBodies": {
        695: ("tableWidth", "impl::resolve::closure::impl::call_mut"),
    },
}
FIELDS = {
    0: "Parameters geometry code context role",
    1: ("Parameters logical_vars width lane_vars base_modulus extension_degree "
        "basis_products zk_blinding inner batchfold"),
    5: "Code _",
    9: "Commitment root",
    10: "DeferredStageClaim table_indices queries values_per_table ntt_poly_size",
    12: "LiftRowLayout phys_rows row_map",
    13: "Proof directory physical rounds targets authentication",
    28: "Pending queries values layouts explicit counts child",
    40: "Group root rows",
    43: "Directory trees slots sizes",
    48: "LiftParameters total_vars lift_vars num_rows inner zk_tail_len",
    56: "Claim seed groups point targets",
    60: "Authentication answers base roots extensions final_table",
    63: "Setup stages tag",
    71: "Opening symbols path",
    73: "Round answers polys opening",
    124: "Stage plan rows samples draws",
    134: "Tape _",
    135: "Residual explicit scale terms powers",
    144: "Claims value points ids values",
    152: "Plan k n root kind weights",
}


def extract(rust, target, dest):
    tools = runpy.run_path(str(ROOT / "scripts/check-hayate-source.py"))
    tools["check_tools"]()
    tools["check_rayon"](rust)
    command = [tools["TOOLS"] / "charon", "cargo", "--ullbc", "--monomorphize",
               "--sysroot", "default", "--mir", "elaborated", "--precise-drops",
               "--start-from-if-exists", ENTRY, "--dest-file", dest, "--",
               "--release", "--locked", "--offline", "-p", "pcs",
               "--features", "projected-pbs", "--lib"]
    subprocess.run(command, cwd=rust, check=True, env={
        **os.environ, "CARGO_TARGET_DIR": str(target), "RUST_MIN_STACK": "67108864"})


def sha(data):
    return hashlib.sha256(json.dumps(data, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def check_layout(c):
    opts = c.mod["options"]
    require(c.mod["crate_name"] == "pcs" and opts["monomorphize"] and opts["precise_drops"]
            and opts["mir"] == "Elaborated" and opts["start_from_if_exists"] == [ENTRY]
            and not opts["opaque"] and not opts["exclude"], "wrong projected root or options")
    for idx, line in FIELDS.items():
        name, *fields = line.split()
        d = c.types[idx]
        require(path(d).endswith("::" + name) and
                [f["name"] or "_" for f in d["kind"]["Struct"]] == fields, name, fields)
    degree = c.mod["global_decls"][15]
    require(path(degree) == "algebra::extension::binomial_extension::impl::D#1" and
            degree["item_meta"]["name"][-1]["Instantiated"]["skip_binder"]["const_generics"]
            [0]["kind"]["Literal"]["Scalar"]["Unsigned"] == ["Usize", "6"], "extension degree")
    for i, d in enumerate(c.types):
        if not d:
            continue
        expected = {"pcs::matrix_weighted::whir::InnerParams": ["Plain", "Lifted"],
                    "core::option::Option": ["None", "Some"],
                    "core::ops::control_flow::ControlFlow": ["Continue", "Break"],
                    "core::result::Result": ["Ok", "Err"]}.get(path(d))
        if expected:
            tags = [(v["name"], v["discriminant"]["Scalar"]["Signed"]) for v in d["kind"]["Enum"]]
            require(tags == [(n, ["Isize", str(k)]) for k, n in enumerate(expected)], i, tags)


def render(file):
    return render_crate(Crate(file))


def render_crate(c):
    check_layout(c)
    rebase_types(c, 0)
    seen = set()
    inventory = ["# Projected PBS library. Types, function signatures and source text.",
                 f"types {len(c.ids)} {sha(c.ids)}"]
    result = {}
    total = 0
    for module, entries in BODIES.items():
        code = module == "CodeBodies"
        prefix = CODE if code else DEFERRED
        source = "pcs/src/" + ("projected/joint.rs" if code else "matrix_weighted/whir/projected.rs")
        lines = ["module", "public import FormalProof4FHE.HasteBoots.HayateRustUllbc", "",
                 "@[expose] public section",
                 "-- Generated by scripts/check-hayate-joint-source.py from release Charon ULLBC.",
                 "namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Library",
                 "open HayateRustUllbc", "", "set_option maxRecDepth 24000",
                 "set_option maxHeartbeats 8000000", ""]
        for i, (key, suffix) in entries.items():
            d = c.functions[i]
            meta = d["item_meta"]
            require(d["def_id"] == i and path(d) == prefix + suffix
                    and c.mod["files"][meta["span"]["data"]["file_id"]]["name"] == {"Local": source}
                    and meta["source_text"] and not d["signature"]["is_unsafe"], i, key)
            body = d["body"]["Unstructured"]
            f = Function(key, path(d), body["body"], body["locals"]["locals"],
                         meta["source_text"], len(d["signature"]["inputs"]))
            s = ullbc.body(c, f, d)
            total += len(reachable(f))
            seen.add(i)
            seen.update(map(int, re.findall(r"\.direct (\d+) ", s)))
            lines += ["-- " + path(d), "def " + key + " : Body := " + s, ""]
        result[LEAN / f"HayateJoint{module}.lean"] = "\n".join(
            lines + ["end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Library", ""])
    for i in sorted(seen):
        d = c.functions[i]
        inventory.append(f'{i} {path(d)} {sha(d["signature"])} {sha(d["item_meta"]["source_text"])}')
    result[ROOT / "scripts/hayate_rust/joint-calls.txt"] = "\n".join(inventory) + "\n"
    return result, total, len(seen)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rust", type=Path, default=ROOT.parent / "HasteBoots")
    parser.add_argument("--target-dir", type=Path, default=ROOT / "build/projected-source-target")
    parser.add_argument("--write", action="store_true", help="regenerate checked-in inputs for review")
    args = parser.parse_args()
    (ROOT / "build").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="joint-", dir=ROOT / "build") as folder:
        file = Path(folder) / "library.ullbc"
        extract(args.rust.resolve(), args.target_dir.resolve(), file)
        files, total, calls = render(file)
    check = runpy.run_path(str(ROOT / "scripts/check-hayate-projected-source.py"))["check_file"]
    for name, content in files.items():
        check(name, content, args.write)
    print(f"Checked {total} normal blocks and {calls} declaration identities in projected PBS.")


if __name__ == "__main__":
    main()
