#!/usr/bin/env python3
"""Audit projected setup, weight preparation, base commitment and verification."""

import argparse
import difflib
import hashlib
import json
import os
import re
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from hayate_rust import commitment, foreign, gold, keccak, packed, prime, ullbc
from hayate_rust.concrete import EXT, GOLD, instance, source
from hayate_rust.project import Crate, Function, path, reachable, rebase_types, require


ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "FormalProof4FHE/HasteBoots/HayateSwitchSource.lean"
CALLS = ROOT / "scripts/hayate_rust/projected-calls.txt"
VERIFY = "reduction::protocol::verify"
PREFIX = "hayate_codes::"
NAMESPACE = "FormalProof4FHE.HasteBoots.HayateSwitch.Source"
HELPERS = {
    "Linear": {
        "nextValue": 52,
        "initialResidual": 26,
        "collapseChunk": 238,
        "newClaims": 36,
        "batch": 38,
    },
    "Tape": {
        "bind": 30,
        "pack": 67,
        "fields": 21,
        "absorb": 56,
        "start": 16,
        "words": 68,
    },
    "Draw": {
        "readWord": 182,
        "belowModulus": 184,
        "nextLimb": 387,
        "makeElement": 186,
        "draw": 23,
        "points": 17,
        "maskIndex": 200,
        "indices": 32,
    },
    "Open": {
        "authenticate": 34,
        "values": 35,
        "oneColumn": 236,
        "extensionStep": 404,
    },
    "Sparse": {
        "outOfOrder": 301,
        "sparse": 97,
    },
    "Hash": {
        "sliceAt": 400,
        "hashGroups": 226,
        "makeBuffer": 392,
        "leafHash": 428,
        "leafStep": 394,
        "leaves": 207,
    },
    "Lane": {
        "laneCoordinate": 266,
        "laneEqual": 268,
        "checkLane": 55,
    },
    "Orbit": {
        "transform": 271,
        "reverseAt": 418,
        "window": 254,
        "valueAt": 445,
        "applyRow": 408,
        "projectRow": 372,
        "encode": 168,
    },
    "Expand": {
        "equality": 24,
    },
    "Power": {
        "power": 153,
        "factors": 249,
        "appendPower": 251,
    },
    "Accumulate": {
        "powers": 146,
        "add": 39,
    },
    "Shrink": {
        "fold": 48,
        "foldMut": 262,
        "foldRow": 263,
    },
    "Finish": {
        "finish": 37,
        "partialMut": 240,
        "partialSum": 241,
    },
}
LAYOUTS = {
    0: ("reduction::Setup", "stages tag"),
    2: ("reduction::weights::Prepared", "weights digest"),
    5: ("reduction::Proof", "roots rounds final_table"),
    6: ("reduction::Stage", "plan rows samples draws"),
    11: ("reduction::Round", "answers polys opening"),
    22: ("reduction::linear::Residual", "explicit scale terms powers"),
    24: ("reduction::Opening", "symbols path"),
    26: ("reduction::linear::Claims", "value points ids values"),
    33: ("Plan", "k n root kind weights"),
    39: ("reduction::linear::Tensor", "scale factors"),
}


WEIGHTS = {
    "weightBlock": 0,
    "weightHash": 1,
    "weightHeader": 2,
    "weightDigest": 3,
    "weightPrepare": 4,
    "weightWidth": 5,
    "weightPack": 13,
    "weightInitMut": 45,
    "weightInit": 46,
    "weightBatchMut": 48,
    "weightBatch": 49,
    "weightBuffer": 77,
}
SETUP = {
    "geometry": 0,
    "setupCount": 1,
    "countWords": 26,
    "checkFile": 15,
    "invalidWord": 98,
    "loadSetup": 3,
    "nextWeight": 41,
    "buildSetup": 20,
    "fromWeights": 60,
    "setupPack": 77,
    "sampleSetup": 11,
    "setupFill": 28,
    "createSetup": 2,
}
DOMAINS = {
    "whirNew": 103,
    "whirSchedule": 130,
    "whirFirst": 138,
    "foldDefault": 139,
    "finalDefault": 140,
    "checkedRoot": 155,
    "squareFn": 169,
    "minusFn": 172,
    "squareN": 176
}
FFT_GROUPS = {
    "DifCache": {
        "cachedPlan": 498,
        "matchingPlan": 522,
        "planLookup": 542,
        "planEqual": 545,
    },
    "DifPowers": {
        "difTwiddles": 495,
        "difPowers": 520,
        "twiddleMul": 536,
    },
    "DifLanes": {
        "difLanes": 532,
        "difButterfly": 517,
        "difPartition": 530,
    },
    "DifBase": {
        "fftBase": 455,
        "difVisit": 496,
        "difVisitCall": 519,
        "difParallel": 552,
        "difTile": 555,
        "difOffset": 568,
    },
    "DifSerial": {
        "fftSerial": 460,
        "serialChunk": 494,
    },
    "DifButterfly": {
        "difPow": 509,
        "sparseChunk": 482,
        "sparseTile": 485,
        "denseChunk": 488,
        "denseTile": 491,
    },
    "DifTop": {
        "fftNtt": 381,
        "fftStaged": 419,
    },
}
FFT = {name: ident for group in FFT_GROUPS.values() for name, ident in group.items()}
ALGEBRA_PATHS = ["algebra::goldilocks::extension", "algebra::extension::binomial_extension",
                 "algebra::modulus::goldilocks"]
ALGEBRA_GROUPS = {
    "Wide": {
        "goldAdd": 425,
        "goldScale": 426,
        "goldMerge": 490,
        "goldFinish": 427,
    },
    "Multiply": {
        "goldProduct": 317,
    },
    "Mac": {
        "goldMac": 437,
    },
    "Acc": {
        "goldAccDefault": 434,
        "goldAccFinish": 435,
    },
    "WideProduct": {
        "extensionMultiply": 80,
        "specializedMultiply": 199,
        "assignMultiply": 118,
    },
    "DotScalar": {
        "goldScalar": 325,
        "goldSum": 436,
        "goldSumLane": 525,
    },
    "FieldScalar": {
        "fieldZero": 76,
        "fieldOne": 74,
        "fieldScale": 164,
        "fieldScaleLane": 399,
    },
    "FieldAssign": {
        "fieldAddAssign": 89,
        "fieldSubAssign": 82,
        "fieldScaleAssign": 379,
    },
    "FieldAdd": {
        "fieldAdd": 142,
        "fieldSub": 167,
    },
    "FieldCast": {
        "fieldView": 66,
        "fieldGenerate": 315,
        "fieldRead": 506,
        "fieldCopy": 526,
    },
    "BaseScalar": {
        "baseAdd": 572,
        "baseFinish": 571,
        "baseFinishLane": 562,
        "baseViewLane": 560,
    },
    "BaseStep": {
        "baseStep": 563,
        "baseRows": 527,
    },
    "BaseDispatch": {
        "extensionBase": 370,
        "specializedBase": 454,
        "selectBase": 507,
    },
    "WideDispatch": {
        "extensionDot": 25,
        "specializedDot": 84,
        "selectDot": 212,
    },
}
ALGEBRA = {name: ident for group in ALGEBRA_GROUPS.values() for name, ident in group.items()}
VECTOR_PATHS = [*ALGEBRA_PATHS, "algebra::goldilocks::simd_avx512"]
VECTOR_GROUPS = {
    "VectorOps": {
        "avxProduct": 556,
        "avxMac": 512,
        "avxAdd": 507,
        "avxSub": 550,
        "avxCanon": 508,
        "avxReduce128": 548,
        "avxMul": 506,
        "avxReduce192": 504,
    },
    "VectorData": {
        "avxGather": 444,
        "avxSum": 505,
        "avxZero": 439,
    },
    "VectorMac": {
        "avxAccumulate": 445,
    },
    "VectorTile": {
        "avxFinish": 442,
        "avxDot": 327,
    },
    "VectorBase": {
        "avxBase": 570,
        "avxBaseFinish": 642,
    },
}
VECTORS = {name: ident for group in VECTOR_GROUPS.values() for name, ident in group.items()}
EXTRA = {
    "Weight": ("reduction::weights", WEIGHTS, "projected-weights.txt"),
    "Setup": ("reduction::setup", SETUP, "projected-setup.txt"),
}


HASH_PATHS = ["pcs::utils::hash"]
HASH_GROUPS = {
    "HashEngine": {"digestView": 29, "shakeDefault": 199, "shakeNew": 86,
                   "shakeUpdate": 87, "shakeReset": 90},
    "HashParallel": {"shakeEight": 324, "shakeEqual": 441, "shakeWrap": 443, "shakeSingle": 445},
}
HASHES = {name: ident for group in HASH_GROUPS.values() for name, ident in group.items()}


GOLD_PATHS = ["algebra::goldilocks", "algebra::modulus::goldilocks",
              "algebra::extension::binomial_extension", "algebra::extension::helper"]
PLAN_PATHS = ["pcs::whir", "algebra::goldilocks", "algebra::modulus::goldilocks",
              "algebra::transformation::concrete"]
NATIVE_PATHS = [*PLAN_PATHS, "algebra::field::canonicalize_chunk"]
PRIME_PATHS = [*NATIVE_PATHS, "concrete_ntt", "pulp::x86::v3"]
NATIVE_GROUPS = {
    "NativeNormal": {"canonicalWord": 536, "canonicalChunk": 511, "planTransform": 515},
    "NativePair": {"pairDispatch": 513, "pairVector": 543},
    "NativeEntry": {"initGet": 623, "firstCompare": 625, "firstClone": 626,
                    "nextCompare": 628, "nextClone": 629},
    "NativeEntryInit": {"initStore": 651, "initCompare": 653, "mergeCompare": 671},
    "NativePublish": {"storeTable": 655, "initTable": 614},
    "NativeGet": {"getTable": 590},
}
NATIVE_BODIES = {name: i for group in NATIVE_GROUPS.values() for name, i in group.items()}
ROOT_GROUPS = {
    "PlanNeg": {"goldNeg": 211, "wordNeg": 233},
    "PlanTable": {"planNew": 227, "planRoot": 192, "planGenerate": 193},
    "PlanEntries": {"rootInit": 218, "rootPoison": 219, "rootCompare": 221,
                    "tableCompare": 264, "tableClone": 265, "rootSearch": 222},
    "PlanRoot": {"getRoot": 158},
}
ROOT_BODIES = {name: i for group in ROOT_GROUPS.values() for name, i in group.items()}
COMPARE_PATHS = ["algebra::extension::binomial_extension", "core::cmp::PartialEq::ne",
                 "core::array::equality", "core::slice::cmp"]
COMPARE = {"extensionNe": 40, "extensionEq": 153, "arrayEq": 278, "arraySpec": 385,
           "sliceEq": 447, "limbNe": 488}
READER = "reduction::reader::decode"
READER_GROUPS = {
    "ReaderCount": {"readerCount": 9},
    "ReaderLeaf": {"readerDigest": 15, "readerWord": 65},
    "ReaderField": {"readerField": 26, "readerPair": 74},
    "ReaderOuter": {"readerRound": 20, "readerProof": 0},
    "ReaderList": {"readerDigests": 1, "readerRounds": 4, "readerFields": 6,
                   "readerPairs": 56, "readerWords": 58},
}
READERS = {name: ident for group in READER_GROUPS.values() for name, ident in group.items()}
GOLD_GROUPS = {
    "GoldCarry": {"goldAsm": 510, "goldSplit": 509, "goldReduce": 445, "goldLong": 438},
    "GoldOps": {"wordAdd": 327, "wordSub": 283, "wordMul": 326,
                "wordAddAssign": 328, "wordSubAssign": 408, "wordMulAssign": 286},
    "GoldField": {"goldPlus": 208, "goldSub": 162, "goldMul": 206,
                  "goldAddAssign": 209, "goldSubAssign": 287, "goldMulAssign": 166},
    "GoldCast": {"goldZero": 198, "goldOne": 160, "goldNew": 322, "goldValue": 184,
                 "goldCanon": 311, "goldView": 485, "goldEqual": 413,
                 "goldArray": 196, "goldFill": 435},
}
GOLD_BODIES = {name: ident for group in GOLD_GROUPS.values() for name, ident in group.items()}


# The first interned type number depends on unrelated crate declarations.
# Keep the previous numbering for each entry point. Only Charon's two
# explicit hash-consing forms contain these references. Declaration IDs,
# locals, constants, branches and instruction order are untouched.
FIRST_TYPE = {"crate::" + VERIFY: 372, "crate::reduction::weights": 428,
              "crate::reduction::setup": 470, "crate::" + READER: 339,
              "crate::" + commitment.ROOT: 384}


def projected_crate(file):
    c = Crate(file)
    root, = c.mod["options"]["start_from_if_exists"]
    rebase_types(c, FIRST_TYPE[root])
    return c


def type_inventory(crates):
    out = ["# Projected Charon type tables after uniform renumbering.",
           "# Root, number of entries, SHA-256 of the complete table."]
    for name, c in sorted(crates.items()):
        table = json.dumps(c.ids, sort_keys=True, separators=(",", ":")).encode()
        out.append(f"{name} {len(c.ids)} {hashlib.sha256(table).hexdigest()}")
    return "\n".join(out) + "\n"


def default_includes(root):
    return ["pcs::whir"] if root == "reduction::setup" else []


def extract(rust, dest, target, root=VERIFY, *, includes=None):
    tools = runpy.run_path(str(ROOT / "scripts/check-hayate-source.py"))
    tools["check_tools"]()
    tools["check_rayon"](rust)
    command = [tools["TOOLS"] / "charon", "cargo", "--ullbc", "--monomorphize",
               "--sysroot", "default", "--mir", "elaborated", "--precise-drops",
               "--start-from-if-exists", "crate::" + root, "--dest-file", dest,
               "--", "--release", "--locked", "--offline", "-p", "pcs",
               "--example", "hayate_codes"]
    names = includes if includes is not None else default_includes(root)
    k = command.index("--dest-file")
    command[k:k] = [arg for name in names for arg in ("--include", name)]
    subprocess.run(command, cwd=rust, check=True, env={
        **os.environ, "CARGO_TARGET_DIR": str(target), "RUST_MIN_STACK": "67108864"})


def check_options(c, ids):
    for i in ids:
        d = c.types[i]
        require(path(d) == "core::option::Option" and
                [(v["name"], len(v["fields"]), v["discriminant"]["Scalar"]["Signed"])
                 for v in d["kind"]["Enum"]] ==
                [("None", 0, ["Isize", "0"]), ("Some", 1, ["Isize", "1"])],
                "review Option layout", i)


def routine(crate, name):
    full = PREFIX + name
    matches = [d for d in crate.functions if d and path(d) == full and "Unstructured" in d["body"]]
    require(len(matches) == 1, full, "expected one release body", len(matches))
    decl = matches[0]
    body = decl["body"]["Unstructured"]
    f = Function(name, full, body["body"], body["locals"]["locals"],
                 decl["item_meta"]["source_text"], len(decl["signature"]["inputs"]))
    return f, decl


def shared(crate, t):
    _, inner, mode = crate.resolve(t)["Ref"]
    require(mode == "Shared", "expected immutable reference", t)
    return inner


def check_signature(c, decl, accessor):
    for n, (layout, fields) in LAYOUTS.items():
        ty = c.types[n]
        require(path(ty) == PREFIX + layout and
                [f["name"] for f in ty["kind"]["Struct"]] == fields.split(),
                "review verifier field projections", n, layout)
    for ident, layout, fields in (
        (42, "pcs::utils::merkle_tree::MerkleMultiProof", ["aux_hashes"]),
        (31, "core::ops::range::Range", ["start", "end"]),
    ):
        ty = c.types[ident]
        require(path(ty) == layout and
                [f["name"] for f in ty["kind"]["Struct"]] == fields,
                "review sparse proof field projections", ident)
    require(path(c.types[89]) == "core::ops::range::RangeFrom" and
            [f["name"] for f in c.types[89]["kind"]["Struct"]] == ["start"],
            "check the range used to index the coefficient tail")
    # These library types are opaque. Check the identities used by the
    # compiler projections. The box operations have explicit frame semantics.
    for ident, name in [
        (56, "alloc::boxed::Box"), (60, "core::ptr::unique::Unique"),
        (57, "core::mem::maybe_uninit::MaybeUninit"),
        (62, "core::mem::manually_drop::ManuallyDrop"),
        (63, "core::mem::maybe_dangling::MaybeDangling"),
    ]:
        require(path(c.types[ident]) == name, "review boxed initializer", ident)
    variant = c.types[43]
    require(path(variant) == PREFIX + "Variant" and
            [(v["name"], [f["name"] for f in v["fields"]], v["discriminant"]["Scalar"]["Signed"])
             for v in variant["kind"]["Enum"]] ==
            [("Rs", [], ["Isize", "0"]), ("Projected", ["width"], ["Isize", "1"]),
             ("Augmented", ["step"], ["Isize", "2"])], "review code variants")
    check_options(c, (9, 18, 25, 30, 35, 36, 47, 58, 74, 76, 79, 81, 88, 91, 95,
              105, 119, 134, 135, 136, 138, 169, 173, 178, 181, 186, 188))
    cow = c.types[37]
    require(path(cow) == "alloc::borrow::Cow" and
            [(v["name"], len(v["fields"]), v["discriminant"]["Scalar"]["Signed"])
             for v in cow["kind"]["Enum"]] ==
            [("Borrowed", 1, ["Isize", "0"]), ("Owned", 1, ["Isize", "1"])],
            "review Cow layout")
    tape = c.types[20]
    require(path(tape) == PREFIX + "reduction::Tape" and
            [c.ty_name(f["ty"]) for f in tape["kind"]["Struct"]] ==
            ["pcs::utils::hash::Digest512"], "review the tape digest")
    sig = decl["signature"]
    require(not sig["is_unsafe"] and c.resolve(sig["output"]) == {"Literal": "Bool"},
            "unexpected verifier result")
    args = [shared(c, x) for x in sig["inputs"]]
    require(len(args) == 5 and [c.ty_name(args[i]) for i in (0, 1, 2, 4)] == [
        PREFIX + LAYOUTS[0][0], "pcs::utils::hash::Digest512",
        PREFIX + LAYOUTS[2][0], PREFIX + LAYOUTS[5][0]], "unexpected verifier inputs")
    weights = shared(c, c.types[2]["kind"]["Struct"][0]["ty"])
    values = accessor["signature"]
    require(c.resolve(weights) == c.resolve(args[3]) == c.resolve(shared(c, values["output"]))
            and len(values["inputs"]) == 1
            and c.ty_name(shared(c, values["inputs"][0])) == PREFIX + LAYOUTS[2][0],
            "weight slice or accessor changed")
    element = c.resolve(args[3])["Slice"]
    inst = instance(c.types[c.resolve(element)["Adt"]["id"]["Adt"]])
    require(c.ty_name(element) == EXT and list(map(c.ty_name, inst["types"])) == [GOLD]
            and [arg["kind"] for arg in inst["const_generics"]] ==
            [{"Literal": {"Scalar": {"Unsigned": ["Usize", "6"]}}}],
            "expected the sextic extension of Goldilocks")


def helper(c, name, ident):
    decl = c.functions[ident]
    external = DOMAINS.get(name) == ident and path(decl).startswith("pcs::whir::")
    external |= prime.BODIES.get(name) == ident and path(decl).startswith(
        ("concrete_ntt::", "pulp::x86::v3::"))
    external |= FFT.get(name) == ident and path(decl).startswith("pcs::whir::")
    external |= ALGEBRA.get(name) == ident and path(decl).startswith("algebra::")
    external |= NATIVE_BODIES.get(name) == ident and path(decl).startswith("algebra::")
    external |= ROOT_BODIES.get(name) == ident and path(decl).startswith("algebra::")
    external |= keccak.BODIES.get(name) == ident and path(decl).startswith(keccak.PREFIX)
    external |= commitment.BODIES.get(name) == ident and path(decl).startswith("pcs::utils::")
    external |= COMPARE.get(name) == ident and path(decl).startswith(("core::", "algebra::"))
    external |= GOLD_BODIES.get(name) == ident and path(decl).startswith("algebra::")
    external |= HASHES.get(name) == ident and path(decl).startswith("pcs::utils::hash::")
    external |= VECTORS.get(name) == ident and path(decl).startswith(packed.PREFIX)
    require(decl["def_id"] == ident and (decl["item_meta"]["is_local"] or external),
            "unexpected helper body", name)
    body = decl["body"]["Unstructured"]
    f = Function(name, path(decl), body["body"], body["locals"]["locals"],
                 decl["item_meta"]["source_text"], len(decl["signature"]["inputs"]))
    return f, decl


def render_helpers(c, group):
    text = ["module", "public import FormalProof4FHE.HasteBoots.HayateRustUllbc", "",
            "@[expose] public section",
            "-- Generated by scripts/check-hayate-projected-source.py from Charon ULLBC.",
            "namespace " + NAMESPACE + ".Code", "open HayateRustUllbc", "",
            "set_option maxRecDepth 24000", "set_option maxHeartbeats 8000000", ""]
    for name, ident in group.items():
        f, decl = helper(c, name, ident)
        if prime.BODIES.get(name) == ident:
            f = prime.lower(c, f)
        elif name == "goldAsm":
            f = gold.lower(c, f)
        elif VECTORS.get(name) == ident or name == "pairVector":
            f = packed.lower(c, f)
        elif name == "selectBase":
            f = packed.base_dispatch(c, f)
        text += ["-- " + f.full_name, "def " + name + " : Body := " + ullbc.body(c, f, decl), ""]
    return "\n".join(text + ["end " + NAMESPACE + ".Code", ""])


def check_constant(c, rust, ident, name, ty, params, filename, line):
    # Charon leaves dependency constants opaque. Check the concrete
    # instantiation and the declaration at rustc's actual span.
    decl = c.mod["global_decls"][ident]
    require(path(decl) == name and foreign.rust_type(c, decl["ty"]) == ty
            and foreign.parameters(c, decl) == params, "review associated constant", name)
    target, args = decl["value"]["kind"]["Call"]
    f = c.functions[target["kind"]["Fun"]["Regular"]]
    require(not args and path(f) == name and f["body"] == "Opaque"
            and f["item_meta"]["span"] == decl["item_meta"]["span"],
            "unexpected constant initializer", name)
    span = f["item_meta"]["span"]["data"]
    file = c.mod["files"][span["file_id"]]["name"]["Local"]
    require(file == filename and
            (rust / file).read_text().splitlines()[span["beg"]["line"]-1].strip() == line,
            "review associated constant declaration", name)


def check_sampling(c, rust):
    bits = c.mod["global_decls"][31]
    ty = bits["item_meta"]["name"][2]["Impl"]["Ty"]["skip_binder"]
    require(path(bits) == "core::num::impl::BITS" and
            foreign.rust_type(c, ty) == "usize" and foreign.rust_type(c, bits["ty"]) == "u32",
            "review usize::BITS")

    check_constant(c, rust, 0, "algebra::extension::binomial_extension::impl::D#1",
                   "usize", (GOLD, "6"), "algebra/src/extension/binomial_extension.rs",
                   "const D: usize = D;")
    check_constant(c, rust, 66, "algebra::goldilocks::impl::MODULUS_VALUE",
                   "u64", (), "algebra/src/goldilocks/mod.rs",
                   "const MODULUS_VALUE: Self::Value = modulus::GOLDILOCKS_P;")
    directory = rust / "algebra/src/modulus"
    require("pub use goldilocks::{GoldilocksModulus, P as GOLDILOCKS_P, to_canonical_u64};"
            in (directory / "mod.rs").read_text().splitlines() and
            "pub const P: u64 = 0xFFFF_FFFF_0000_0001;"
            in (directory / "goldilocks/mod.rs").read_text().splitlines(),
            "review the Goldilocks rejection threshold")
    for ident, expected in {
        66: "fn as_base_slice(&self) -> &[F] { &self.value }",
        295: ("fn from_base_fn<Fn: FnMut(usize) -> F>(f: Fn) -> Self "
              "{ Self { value: array::from_fn(f), } }"),
        424: "fn new(value: Self::Value) -> Self { Self(value) }",
        179: "fn value(self) -> Self::Value { to_canonical_u64(self.0) }",
    }.items():
        require(" ".join(source(c, c.functions[ident], rust).split()) == expected,
                "review the field adapter", ident)
    for old, new in [(4618, 20003), (13181, 20102)]:
        require(foreign.type_key(c, {"Deduplicated": old}) ==
                foreign.type_key(c, {"Deduplicated": new}),
                "expected a region-only draw closure cast", old, new)
    require(path(c.types[31]) == "core::ops::range::Range" and
            [f["name"] for f in c.types[31]["kind"]["Struct"]] == ["start", "end"],
            "review Range layout")


def check_callbacks(c, rust, defs):
    # Identify callbacks by the actual captured types, even at sites
    # where different instantiations have the same display name.
    check_closures(c, defs, [
        (105, 1, 238), (190, 0, 182), (69, 1, 184), (70, 1, 186),
        (295, 0, 387), (92, 1, 200), (103, 1, 236), (339, 2, 404),
        (203, 1, 301), (331, 0, 400), (304, 0, 392), (314, 1, 394),
        (144, 1, 249), (146, 3, 251), (152, 1, 262), (152, 1, 263),
        (120, 1, 240), (120, 1, 241),
        (51, 1, 55), (166, 1, 266), (172, 1, 268), (382, 1, 418), (275, 1, 372),
    ], shared_ids={418, 372, 263, 241}, special={400})
    check_method_arg(c, rust, defs, 320, 1, 321, "alloc::vec::impl::as_slice")
    check_method_arg(c, rust, defs, 59, 1, 57, "alloc::slice::impl::to_vec")


def check_closures(c, defs, entries, shared_ids, special=(), suffixes=None):
    for caller, arg, callback in entries:
        capture = c.functions[caller]["signature"]["inputs"][arg]
        receiver = c.functions[callback]["signature"]["inputs"][0]
        _, inner, mode = c.resolve(receiver)["Ref"]
        suffix = "::call_mut<134>" if callback in special else "::call_mut"
        expected = "Mut"
        if callback in shared_ids:
            suffix, expected = "::call", "Shared"
        suffix = (suffixes or {}).get(callback, suffix)
        require(defs[callback].definition.endswith(suffix) and mode == expected
                and foreign.type_key(c, inner) == foreign.type_key(c, capture),
                "review closure", caller, callback)


def check_method_arg(c, rust, defs, caller, arg, expected, name):
    item = c.functions[caller]["signature"]["inputs"][arg]
    ident = c.resolve(item)["FnDef"]["skip_binder"]["kind"]["Fun"]["Regular"]
    decl = c.functions[ident]
    require(ident == expected and path(decl) == name, "review function argument", caller, arg)
    defs[ident] = foreign.declaration(c, rust, projected_source, decl, path(decl))


def resolve_call(c, kind):
    if "Trait" not in kind:
        return kind["Fun"]["Regular"]
    ref, method = kind["Trait"]
    info = c.resolve(ref)
    impl = info["kind"]["TraitImpl"]["id"]
    trait = info["trait_decl_ref"]["skip_binder"]["id"]
    dest = {(43, 318, 0): 445, (5, 103, 0): 251, (5, 3, 0): 28,
            (46, 121, 0): 172, (46, 118, 0): 169,
            (5, 363, 0): 519, (43, 377, 0): 536, (43, 380, 0): 542,
            (43, 383, 0): 545, (43, 361, 0): 517,
            (5, 530, 0): 928}.get((trait, impl, method))
    require(dest is not None, "review monomorphized dispatch", trait, impl, method)
    src = c.functions[dest]["src"]["TraitImpl"]
    require(src["impl_ref"]["id"] == impl and src["trait_ref"]["id"] == trait and
            src["item_id"] == {"Method": method} and not src["reuses_default"],
            "review closure implementation", dest)
    return dest


def unlinked_calls(c, checked):
    require(len(set(checked)) == len(checked), "repeated projected body")
    other = set()
    for caller in checked:
        f, _ = helper(c, "body", caller)
        for block in reachable(f):
            end = f.blocks[block]["terminator"]["kind"]
            if "Call" not in end:
                continue
            callee = resolve_call(c, end["Call"]["call"]["func"]["Regular"]["kind"])
            d = c.functions[callee]
            if d["item_meta"]["is_local"] and callee not in checked:
                other.add((caller, block, callee, path(d)))
    return other


def check_local_calls(c, roots):
    """Every direct local call must have an extracted body on the projected path."""
    checked = [ident for group in HELPERS.values() for ident in group.values()]
    other = unlinked_calls(c, checked + roots)
    # Orbit.select proves that the projected layout takes block 6 at
    # the encoder switch. Only variant 2 (the augmented code) takes 7.
    require(other == {(HELPERS["Orbit"]["encode"], 7, 272, PREFIX + "impl::reserved")},
            "review calls outside projected bodies", sorted(other))


def setup_error_adapter(c, call, decl):
    """Charon numbers two identical monomorphizations of io::Error::other separately."""
    sig = decl["signature"]
    actual = call["args"][1]["Const"]["ty"]
    expected = sig["inputs"][1]
    a, b = c.resolve(actual)["FnDef"], c.resolve(expected)["FnDef"]
    f, g = (x["skip_binder"]["kind"]["Fun"]["Regular"] for x in (a, b))
    require((f, g) == (85, 115) and path(c.functions[f]) == "std::io::error::impl::other" and
            dict(c.functions[f], def_id=g) == c.functions[g] and
            dict(a, skip_binder=dict(a["skip_binder"], kind={"Fun": {"Regular": g}})) == b,
            "review duplicate OsError mapper")
    return dict(decl, signature=dict(sig, inputs=[sig["inputs"][0], actual]))


def projected_source(c, d, rust):
    # rustc reports a signature span for the two Fn closures and a
    # declaration span for the constants. Their MIR is checked separately.
    name = path(d)
    if c.mod["options"]["include"] == commitment.PATHS and d["def_id"] in commitment.STUBS:
        return commitment.closure_line(c, d, rust)
    if c.mod["options"]["include"] == PRIME_PATHS:
        return prime.fingerprint(c, d, rust)
    if c.mod["options"]["include"] == COMPARE_PATHS and d["def_id"] in COMPARE.values():
        # Derived and sysroot declarations have no Rust body span.
        key = next(k for k, i in COMPARE.items() if i == d["def_id"])
        return ullbc.body(c, helper(c, key, d["def_id"])[0], d)
    if name.startswith("algebra::goldilocks::goldilocks_ntt::impl::") and name.endswith(
            ("::call_once", "::call_mut")):
        span = d["item_meta"]["span"]["data"]
        file = c.mod["files"][span["file_id"]]["name"]["Local"]
        require(file == "algebra/src/goldilocks/goldilocks_ntt.rs", "review plan callback")
        return (rust / file).read_text().splitlines()[span["beg"]["line"] - 1]
    if name == gold.SHIM:
        return gold.check_source(c, d, rust)
    if name == "algebra::extension::helper::field_to_array::impl::call_mut":
        span = d["item_meta"]["span"]["data"]
        file = c.mod["files"][span["file_id"]]["name"]["Local"]
        require(file == "algebra/src/extension/helper.rs", "review field_to_array closure")
        return (rust / file).read_text().splitlines()[span["beg"]["line"] - 1]
    if name in ("pcs::utils::hash::impl::hash_8x::impl::call_mut",
                "pcs::utils::hash::impl::default"):
        span = d["item_meta"]["span"]["data"]
        file = c.mod["files"][span["file_id"]]["name"]["Local"]
        require(file == "pcs/src/utils/hash.rs", "review hash declaration", name)
        return (rust / file).read_text().splitlines()[span["beg"]["line"] - 1]
    if name == "algebra::extension::binomial_extension::impl::mul::impl::call_mut":
        span = d["item_meta"]["span"]["data"]
        file = c.mod["files"][span["file_id"]]["name"]["Local"]
        require(file == "algebra/src/extension/binomial_extension.rs", "review scalar closure")
        line = (rust / file).read_text().splitlines()[span["beg"]["line"] - 1]
        require(line.strip() == "value: self.value.map(|x| x * rhs),", "review scalar map", line)
        return line
    if name == packed.PREFIX + "dot_base_ext6_avx512::impl::call_mut":
        span = d["item_meta"]["span"]["data"]
        file = c.mod["files"][span["file_id"]]["name"]["Local"]
        require(file == "algebra/src/goldilocks/simd_avx512.rs", "review vector closure")
        return (rust / file).read_text().splitlines()[span["beg"]["line"] - 1]
    if name.startswith("algebra::goldilocks::extension::") and name.endswith(
            ("::EXT_DOT_TILE", "::call_mut", "::impl::default")):
        span = d["item_meta"]["span"]["data"]
        file = c.mod["files"][span["file_id"]]["name"]["Local"]
        require(file == "algebra/src/goldilocks/extension.rs", "review algebra declaration", name)
        return (rust / file).read_text().splitlines()[span["beg"]["line"] - 1]
    if not (name.startswith("pcs::whir::") and
            ("::DEFAULT_" in name or name.endswith(("::call", "::call_mut")))):
        return source(c, d, rust)
    span = d["item_meta"]["span"]["data"]
    file = c.mod["files"][span["file_id"]]["name"]["Local"]
    require(file == "pcs/src/whir.rs", "review WHIR declaration", name)
    return (rust / file).read_text().splitlines()[span["beg"]["line"] - 1]


def add_calls(c, rust, v, defs):
    for block in reachable(v):
        end = v.blocks[block]["terminator"]["kind"]
        if "Call" not in end:
            continue
        call = end["Call"]["call"]
        ident = resolve_call(c, call["func"]["Regular"]["kind"])
        decl = c.functions[ident]
        if ident not in defs:
            defs[ident] = foreign.declaration(c, rust, projected_source, decl, path(decl))
        if v.key == "setupFill" and block == 2:
            decl = setup_error_adapter(c, call, decl)
        action = "call" if defs[ident].kind == "result" else "visit"
        foreign.check_operands(c, v, block, action, call["args"], decl, defs[ident])
    return defs


def inventory(c, rust, v):
    """Pin service signatures and detect helper edits even with unchanged call sites."""
    defs = add_calls(c, rust, v, {})
    require(sorted(defs) == list(range(1, 54)), "review the projected service numbers")
    for group in HELPERS.values():
        for name, ident in group.items():
            f, decl = helper(c, name, ident)
            if ident not in defs:
                defs[ident] = foreign.declaration(c, rust, projected_source, decl, path(decl))
            add_calls(c, rust, f, defs)
    check_callbacks(c, rust, defs)
    return call_inventory(c, defs)


def call_inventory(c, defs):
    lines = [
        "# Generated by scripts/check-hayate-projected-source.py.",
        "# Calls and callbacks in the checked bodies. Rust types omit region names.",
    ]
    for ident, desc in sorted(defs.items()):
        lines.append(f"{ident} {desc.definition}({', '.join(desc.inputs)}) -> {desc.output}")
    lines += ["", "# Review fingerprints of Charon local source spans (SHA-256).",
              "# This catches source drift. The hashes do not certify semantics."]
    local = {}
    for d in c.functions:
        if not (d and d["item_meta"]["is_local"] and "Unstructured" in d["body"]):
            continue
        if path(d).endswith("::drop_glue"):
            continue
        text = d["item_meta"]["source_text"]
        require(text, "missing local source", path(d))
        key = (path(d), hashlib.sha256(text.encode()).hexdigest())
        local.setdefault(key, []).append(d["def_id"])
    for (name, digest), ids in sorted(local.items(), key=lambda pair: pair[1][0]):
        lines.append(f"{','.join(map(str, ids))} {name} {digest}")
    return "\n".join(lines) + "\n"


def check_build(c, root, *, includes=None):
    o = c.mod["options"]
    require(c.mod["crate_name"] == "hayate_codes" and o["precise_drops"]
            and o["mir"] == "Elaborated" and o["monomorphize"]
            and o["include"] == (includes if includes is not None else default_includes(root))
            and o["start_from_if_exists"] == ["crate::" + root], "unexpected build")
    require(c.mod["target_information"] == [{
        "key": "x86_64-unknown-linux-gnu",
        "value": {"target_pointer_size": 8, "is_little_endian": True},
    }], "review verifier word size and byte order")


def check_weights(c, rust, defs):
    target, args = c.mod["global_decls"][0]["value"]["kind"]["Call"]
    require(not args and target["kind"]["Fun"]["Regular"] == WEIGHTS["weightWidth"]
            and path(c.mod["global_decls"][0]) == PREFIX + "reduction::weights::BLOCK",
            "review preparation width")
    check_constant(c, rust, 1, "algebra::extension::binomial_extension::impl::D#1",
                   "usize", (GOLD, "6"), "algebra/src/extension/binomial_extension.rs",
                   "const D: usize = D;")
    binding = c.types[0]
    require(path(binding) == PREFIX + "reduction::weights::Binding" and
            [(v["name"], len(v["fields"]), v["discriminant"]["Scalar"]["Signed"])
             for v in binding["kind"]["Enum"]] ==
            [("Direct", 0, ["Isize", "0"]), ("Chunked", 0, ["Isize", "1"])],
            "review weight mode tags")
    obj = c.types[25]
    require(path(obj) == PREFIX + "reduction::weights::Prepared" and
            [f["name"] for f in obj["kind"]["Struct"]] == ["weights", "digest"],
            "review prepared slice and digest")
    check_options(c, (6, 10, 19, 22, 26, 28, 47))
    check_closures(c, defs, [
        (24, 1, 45), (24, 1, 46), (24, 2, 48), (24, 2, 49), (57, 0, 77),
    ], shared_ids={46, 49})
    check_method_arg(c, rust, defs, 67, 1, 68, "alloc::vec::impl::as_slice")
    for ident, expected in {
        12: "fn as_base_slice(&self) -> &[F] { &self.value }",
        40: "fn value(self) -> Self::Value { to_canonical_u64(self.0) }",
    }.items():
        require(" ".join(source(c, c.functions[ident], rust).split()) == expected,
                "review the preparation field adapter", ident)


def check_setup(c, rust, defs):
    check_constant(c, rust, 2, "algebra::goldilocks::impl::MODULUS_VALUE",
                   "u64", (), "algebra/src/goldilocks/mod.rs",
                   "const MODULUS_VALUE: Self::Value = modulus::GOLDILOCKS_P;")
    for ident, expected in {
        68: "fn value(self) -> Self::Value { to_canonical_u64(self.0) }",
        92: "fn new(value: Self::Value) -> Self { Self(value) }",
    }.items():
        require(" ".join(source(c, c.functions[ident], rust).split()) == expected,
                "review the setup field adapter", ident)

    check_options(c, (14, 24, 39, 43, 46, 48, 50, 68, 109))
    for ids, name, arms in [
        ((5, 10, 12, 15, 20, 27, 35, 56, 62, 97, 98, 100, 101, 105, 106), "core::result::Result", ("Ok", "Err")),
        ((9, 19, 26, 34, 96, 99, 104), "core::ops::control_flow::ControlFlow", ("Continue", "Break")),
    ]:
        for i in ids:
            d = c.types[i]
            require(path(d) == name and
                    [(v["name"], len(v["fields"]), v["discriminant"]["Scalar"]["Signed"])
                     for v in d["kind"]["Enum"]] ==
                    [(arm, 1, ["Isize", str(k)]) for k, arm in enumerate(arms)],
                    "review setup result tags", i)
    for i, name, fields in [
        (3, PREFIX + "reduction::setup::count::closure", []),
        (13, PREFIX + "reduction::setup::create::closure", []),
        (25, "core::ops::range::RangeTo", ["end"]),
        (37, PREFIX + "reduction::setup::checked::closure", []),
        (58, "rand_core#1::os::OsRng", []),
        (16, PREFIX + "reduction::Setup", ["stages", "tag"]),
        (30, PREFIX + "reduction::Stage", ["plan", "rows", "samples", "draws"]),
        (40, PREFIX + "Plan", ["k", "n", "root", "kind", "weights"]),
        (64, "core::ops::range::Range", ["start", "end"]),
        (60, "pcs::whir::Parameters", [
            "num_vars", "blowup", "folding_factors", "domain_shifts", "queries",
            "final_vars", "domain_root", "pow_bits", "beep_samples", "_ext"]),
        (103, "pcs::whir::impl::with_first_folding::closure", []),
        (108, "pcs::whir::impl::with_first_folding::closure#1", []),
        (110, "pcs::whir::impl::with_first_folding::closure#2", []),
        (111, "pcs::whir::impl::with_first_folding::closure#3", []),
    ]:
        require(path(c.types[i]) == name and
                [f["name"] for f in c.types[i]["kind"]["Struct"]] == fields,
                "review setup fields", i)
    require(path(c.types[36]) == "core::io::error::ErrorKind" and
            [v["discriminant"]["Scalar"]["Signed"] for v in c.types[36]["kind"]["Enum"]
             if v["name"] == "InvalidData"] == [["Isize", "21"]], "review InvalidData tag")
    require(path(c.types[41]) == PREFIX + "Variant" and
            [(v["name"], [f["name"] for f in v["fields"]], v["discriminant"]["Scalar"]["Signed"])
             for v in c.types[41]["kind"]["Enum"]] == [
                ("Rs", [], ["Isize", "0"]), ("Projected", ["width"], ["Isize", "1"]),
                ("Augmented", ["step"], ["Isize", "2"])], "review setup code variants")
    require(path(c.types[0]) == PREFIX + "reduction::setup::Geometry" and
            foreign.rust_type(c, c.types[0]["kind"]["Alias"]) ==
            "(usize,usize,usize,usize,usize,usize)", "review setup geometry")

    # The monomorphized closures have their own function and type IDs here.
    check_closures(c, defs, [(5, 1, 26), (51, 1, 98), (11, 0, 28)], shared_ids=set(),
                   suffixes={98: "::call_mut<std::fs::File>"})
    require(path(c.types[22]) == PREFIX + "reduction::setup::load::closure" and
            [foreign.rust_type(c, f["ty"]) for f in c.types[22]["kind"]["Struct"]] ==
            ["&mut core::slice::iter::ChunksExact<u8>"], "review load closure capture")
    for ident, pos in [(20, 1), (60, 3), (106, 0), (41, 0)]:
        require(foreign.rust_type(c, c.functions[ident]["signature"]["inputs"][pos]) ==
                "&mut " + path(c.types[22]), "review repeat_with callback", ident)

    check_constant(c, rust, 49, "algebra::extension::binomial_extension::impl::D#1",
                   "usize", (GOLD, "6"), "algebra/src/extension/binomial_extension.rs",
                   "const D: usize = D;")
    for slot, initializer, name in [(45, 139, "DEFAULT_FOLDING_FACTOR"),
                                    (46, 140, "DEFAULT_FINAL_VARS")]:
        d = c.mod["global_decls"][slot]
        target, args = d["value"]["kind"]["Call"]
        require(not args and path(d) == "pcs::whir::" + name and
                foreign.rust_type(c, d["ty"]) == "usize" and
                target["kind"] == {"Fun": {"Regular": initializer}} and
                path(c.functions[initializer]) == path(d),
                "review default WHIR initializer", slot)
    require(path(c.functions[152]) == "algebra::goldilocks::goldilocks_ntt::impl::get_ntt_root",
            "review Goldilocks table lookup")

    # Domains.specialize replaces the two Fn calls by these concrete
    # implementations. Match every such edge and every WHIR dependency.
    sites = set()
    for name, ident in (SETUP | DOMAINS).items():
        f, _ = helper(c, name, ident)
        for block in reachable(f):
            end = f.blocks[block]["terminator"]["kind"]
            if "Call" not in end:
                continue
            kind = end["Call"]["call"]["func"]["Regular"]["kind"]
            callee = resolve_call(c, kind)
            if path(c.functions[callee]).startswith("pcs::whir::") or callee == 152 or (
                    ident in DOMAINS.values() and "Trait" in kind):
                sites.add((ident, block, callee, "Trait" in kind))
    require(sites == {(60, 9, 103, False), (103, 0, 130, False), (130, 0, 138, False),
                      (138, 51, 152, False), (138, 59, 155, False), (155, 5, 176, False),
                      (155, 7, 176, False), (155, 9, 172, True), (176, 2, 169, True)},
            "review WHIR constructor and Fn dispatch", sites)


def check_fft(c, primary, rust):
    """Match verifier call 381 across the two independent crate extractions."""
    check_build(c, VERIFY, includes=["pcs::whir"])
    defs, dispatch = {}, set()
    for name, ident in FFT.items():
        f, decl = helper(c, name, ident)
        defs[ident] = foreign.declaration(c, rust, projected_source, decl, path(decl))
        add_calls(c, rust, f, defs)
        for block in reachable(f):
            end = f.blocks[block]["terminator"]["kind"]
            if "Call" not in end:
                continue
            kind = end["Call"]["call"]["func"]["Regular"]["kind"]
            if "Trait" in kind:
                dispatch.add((ident, block, resolve_call(c, kind)))
    require(dispatch == {(496, 5, 519), (520, 10, 536), (522, 9, 542),
                         (522, 15, 545), (532, 11, 517)}, "review FFT dispatch", dispatch)
    require({i for i in defs if path(c.functions[i]).startswith("pcs::whir::")} ==
            set(FFT.values()), "review the WHIR FFT call graph")
    entry = primary.functions[381]
    declared = foreign.declaration(primary, rust, source, entry, path(entry))
    body = defs[FFT["fftNtt"]]
    require(body.definition == declared.definition ==
            f"pcs::whir::fft_bit_reversed_ntt<{GOLD}>" and
            body.inputs == declared.inputs and body.output == declared.output,
            "FFT entry mismatch")
    bits = c.mod["global_decls"][31]
    ty = bits["item_meta"]["name"][2]["Impl"]["Ty"]["skip_binder"]
    require(path(bits) == "core::num::impl::BITS" and
            foreign.rust_type(c, ty) == "usize" and foreign.rust_type(c, bits["ty"]) == "u32",
            "review usize::BITS")
    check_options(c, (58, 202, 215, 220, 226))
    for i, name, arms in [
        (225, "core::ops::control_flow::ControlFlow", ("Continue", "Break")),
        (228, "core::result::Result", ("Ok", "Err")),
    ]:
        d = c.types[i]
        require(path(d) == name and
                [(v["name"], len(v["fields"]), v["discriminant"]["Scalar"]["Signed"])
                 for v in d["kind"]["Enum"]] ==
                [(arm, 1, ["Isize", str(k)]) for k, arm in enumerate(arms)],
                "review FFT result layout", i)
    for i, name, fields in [(31, "Range", ["start", "end"]), (198, "RangeTo", ["end"])]:
        require(path(c.types[i]) == "core::ops::range::" + name and
                [f["name"] for f in c.types[i]["kind"]["Struct"]] == fields,
                "review FFT range", i)
    vector = f"alloc::vec::Vec<{GOLD},alloc::alloc::Global>"
    op = f"&pcs::whir::fft_bit_reversed_base::closure<{GOLD}>"
    for i, inputs in {
        200: ["&usize", "&usize", "&" + GOLD], 207: ["&" + GOLD],
        208: ["&usize", "&" + GOLD], 211: ["&" + GOLD], 212: ["&" + GOLD],
        213: [], 214: ["&usize", "&mut " + vector, "&" + vector, op],
        218: [], 219: [], 221: [],
        222: ["&usize", "&" + vector, "&usize", op],
        223: ["&usize", "&" + vector, "&usize", op],
    }.items():
        require(path(c.types[i]).startswith("pcs::whir::") and
                [foreign.rust_type(c, f["ty"]) for f in c.types[i]["kind"]["Struct"]] == inputs,
                "review FFT captures", i)
    callbacks = [(461, 1, 494), (463, 1, 482), (465, 1, 488), (475, 1, 491),
                 (477, 1, 485), (531, 1, 552), (533, 1, 555)]
    shared = {t for _, _, t in callbacks}
    check_closures(c, defs, callbacks, shared, suffixes={t: f"::call<{GOLD}>" for t in shared})
    lines = ["# Generated by scripts/check-hayate-projected-source.py.",
             "# Monomorphized FFT callees in the WHIR-inclusive verifier extraction."]
    for i, d in sorted(defs.items()):
        lines.append(f"{i} {d.definition}({', '.join(d.inputs)}) -> {d.output}")
    return "\n".join(lines) + "\n"


def check_algebra(c, primary, rust):
    """Check signatures, layouts and dispatch in the algebra-inclusive extraction."""
    check_build(c, VERIFY, includes=ALGEBRA_PATHS)
    defs = {}
    # Unlike ordinary Rust calls, the AVX-512 entry requires its feature guards.
    notes = []
    for i, name in [(327, "ext6_dot_avx512"), (529, "dot_base_ext3_avx512"),
                    (531, "dot_base_ext4_avx512"), (533, "dot_base_ext5_avx512"),
                    (535, "dot_base_ext6_avx512")]:
        d = c.functions[i]
        symbol = "algebra::goldilocks::simd_avx512::" + name
        require(path(d) == symbol, "review SIMD entry", name)
        defs[i] = foreign.declaration(c, rust, projected_source, d, symbol, unsafe=True)
    for name, ident in ALGEBRA.items():
        f, d = helper(c, name, ident)
        if name == "selectBase":
            packed.base_dispatch(c, f, notes)
        defs[ident] = foreign.declaration(c, rust, projected_source, d, path(d))
        add_calls(c, rust, f, defs)
    for entry, name in [
        (25, "extensionDot"), (80, "extensionMultiply"), (111, "assignMultiply"),
        (337, "extensionBase"), (76, "fieldZero"), (74, "fieldOne"), (159, "fieldScale"),
        (132, "fieldAddAssign"), (82, "fieldSubAssign"), (346, "fieldScaleAssign"),
        (136, "fieldAdd"), (162, "fieldSub"), (66, "fieldView"), (295, "fieldGenerate"),
        (439, "fieldRead"),
    ]:
        d = primary.functions[entry]
        a = foreign.declaration(primary, rust, source, d, path(d))
        b = defs[ALGEBRA[name]]
        require(a.definition == b.definition and a.inputs == b.inputs and a.output == b.output,
                "algebra entry mismatch", entry, name)
    tile = c.mod["global_decls"][133]
    init, args = tile["value"]["kind"]["Call"]
    require(path(tile) == "algebra::goldilocks::extension::EXT_DOT_TILE" and
            foreign.rust_type(c, tile["ty"]) == "usize" and not args and
            init["kind"] == {"Fun": {"Regular": 485}}, "review dot-product tile constant")
    d = c.functions[485]
    require(path(d) == path(tile) and projected_source(c, d, rust).strip() ==
            "const EXT_DOT_TILE: usize = 1 << 20;", "review tile initializer")
    check_options(c, (58, 64, 201))
    result = c.types[216]
    require(path(result) == "core::result::Result" and
            [(v["name"], len(v["fields"]), v["discriminant"]["Scalar"]["Signed"])
             for v in result["kind"]["Enum"]] ==
            [("Ok", 1, ["Isize", "0"]), ("Err", 1, ["Isize", "1"])],
            "review slice conversion result")
    for i, name, fields, types in [
        (3, "algebra::extension::binomial_extension::BinomialExtensionField", ["value"],
         [f"[{GOLD};6]"]),
        (31, "core::ops::range::Range", ["start", "end"], ["usize", "usize"]),
        (144, "algebra::extension::binomial_extension::impl::mul::closure", [None],
         [f"&{GOLD}"]),
        (199, "algebra::goldilocks::extension::Ext6Acc160", ["u_lo", "u_hi", "w_lo", "w_hi"],
         ["[u128;6]", "[u64;6]", "[u128;5]", "[u64;5]"]),
        (213, "algebra::goldilocks::extension::goldilocks_dot_base_160::closure#3", [None],
         [f"&[{GOLD};6]"]),
        (214, "algebra::goldilocks::extension::goldilocks_dot_base_160::closure#4", [None],
         ["&[((u128,u64),(u128,u64));6]"]),
        (209, "algebra::goldilocks::extension::ext_add::closure", [None, None],
         [f"&[{GOLD};6]"] * 2),
    ]:
        d = c.types[i]
        components = d["kind"]["Struct"]
        require(path(d) == name and [f["name"] for f in components] == fields and
                [foreign.rust_type(c, f["ty"]) for f in components] == types,
                "review algebra layout", i)
    check_closures(c, defs, [(283, 1, 399)], set(),
                   suffixes={399: f"::call_mut<{GOLD},6>"})
    check_closures(c, defs, [(491, 0, 525), (536, 0, 560), (528, 0, 562)], set(),
                   suffixes={i: "::call_mut<6>" for i in (525, 560, 562)})
    lines = ["# Generated by scripts/check-hayate-projected-source.py.",
             "# Algebra calls, monomorphized signatures and available implementation hashes.", *notes]
    for i, d in sorted(defs.items()):
        unsafe = "unsafe " if c.functions[i]["signature"]["is_unsafe"] else ""
        signature = f"{i} {unsafe}{d.definition}({', '.join(d.inputs)}) -> {d.output}"
        lines.append(signature + (f" sha256={d.digest}" if d.digest else ""))
    return "\n".join(lines) + "\n"


def check_once(c, caller, pos, callback):
    """FnOnce takes ownership of the precise monomorphized closure."""
    cap = c.functions[caller]["signature"]["inputs"][pos]
    target = c.functions[callback]
    require(path(target).endswith("::call_once") and
            foreign.type_key(c, cap) == foreign.type_key(c, target["signature"]["inputs"][0]),
            "review consuming closure", caller, pos, callback)


def link_entry(caller, j, body, rust, *, unsafe=False):
    d = caller.functions[j]
    a = foreign.declaration(caller, rust, projected_source, d, path(d), unsafe=unsafe)
    require((a.definition, a.inputs, a.output) == (body.definition, body.inputs, body.output),
            "review native entry", j, path(d))
    if a.digest and body.digest:
        require(a.digest == body.digest, "different source bodies", j, path(d))


def plan_inventory(c, rust, entries, description, unsafe=frozenset()):
    defs = {}
    for i in unsafe:
        d = c.functions[i]
        defs[i] = foreign.declaration(c, rust, projected_source, d, path(d), unsafe=True)
    for name, i in entries.items():
        f, d = helper(c, name, i)
        if i not in defs:
            defs[i] = foreign.declaration(c, rust, projected_source, d, path(d))
        add_calls(c, rust, f, defs)
    lines = ["# Generated by scripts/check-hayate-projected-source.py.", "# " + description]
    for i, d in sorted(defs.items()):
        qualifier = "unsafe " if i in unsafe else ""
        signature = f"{i} {qualifier}{d.definition}({', '.join(d.inputs)}) -> {d.output}"
        lines.append(signature + (f" sha256={d.digest}" if d.digest else ""))
    return defs, "\n".join(lines) + "\n"


def check_plan_global(c, rust, i, name, file, line):
    g = c.mod["global_decls"][i]
    init, args = g["value"]["kind"]["Call"]
    target = c.functions[init["kind"]["Fun"]["Regular"]]
    span = target["item_meta"]["span"]["data"]
    require(not args and path(g) == path(target) == name and
            c.mod["files"][span["file_id"]]["name"]["Local"] == file and
            (rust / file).read_text().splitlines()[span["beg"]["line"]-1].strip() == line,
            "review native constant or cache", i, name)


def check_root(c, setup, words, rust):
    check_build(c, "reduction::setup", includes=PLAN_PATHS)
    defs, inventory = plan_inventory(c, rust, ROOT_BODIES, "Setup root cache and negation.")
    link_entry(setup, 152, defs[158], rust)
    link_entry(setup, 187, defs[211], rust)
    link_entry(words, GOLD_BODIES["goldCanon"], defs[111], rust)
    link_entry(words, GOLD_BODIES["goldNew"], defs[92], rust)
    for caller, callback in [(182, 218), (184, 219), (190, 222), (251, 265)]:
        check_once(c, caller, 1, callback)
    check_closures(c, defs, [(188, 1, 221), (250, 1, 264)], set())
    for i, fields in [
        (23, [(None, "u64")]), (143, []),
        (128, [("root", GOLD), ("plan", "concrete_ntt::prime64::Plan")]),
        (121, []), (122, []), (125, [(None, "&u32")]), (136, [(None, "&u32")]),
        (147, [(None, "&u32")]), (148, []),
    ]:
        require([(v["name"], foreign.rust_type(c, v["ty"]))
                 for v in c.types[i]["kind"]["Struct"]] == fields, "review root layout", i)
    require(c.types[109]["kind"]["Enum"][3]["name"] == "NTTTableError",
            "review plan construction error")
    check_plan_global(c, rust, 2, "algebra::goldilocks::impl::MODULUS_VALUE",
                      "algebra/src/goldilocks/mod.rs",
                      "const MODULUS_VALUE: Self::Value = modulus::GOLDILOCKS_P;")
    check_plan_global(c, rust, 47, gold.MODULUS + "P", "algebra/src/modulus/goldilocks/mod.rs",
                      "pub const P: u64 = 0xFFFF_FFFF_0000_0001;")
    for i, name, ty in [(53, "NTT_ROOTS", "Mutex<Vec<(u32, Goldilocks)>>"),
                        (54, "NTT_TABLE", "ArcSwap<Vec<(u32, Arc<Table>)>>")]:
        check_plan_global(c, rust, i, "algebra::goldilocks::goldilocks_ntt::" + name,
                          "algebra/src/goldilocks/goldilocks_ntt.rs",
                          f"static {name}: OnceLock<{ty}> = OnceLock::new();")
    return inventory


def check_prime(c, native, setup, rust):
    """Check both the concrete-ntt plan constructor and the forward transform."""
    check_build(c, VERIFY, includes=PRIME_PATHS)
    notes = []
    for name, i in prime.BODIES.items():
        prime.lower(c, helper(c, name, i)[0], notes)
    defs, inventory = plan_inventory(c, rust, prime.BODIES,
                                     "Scalar and AVX2 Goldilocks transforms.", prime.UNSAFE)
    prime.check_constants(c, defs)
    prime.check_vectorize(c, defs, resolve_call)
    prime.check_constructor(c, defs, resolve_call)
    check_closures(c, defs, [(918, 1, prime.BODIES["reverseIndex"])], set())
    link_entry(setup, 258, defs[prime.BODIES["rootRead"]], rust)
    link_entry(setup, 254, defs[prime.BODIES["primeNew"]], rust)
    link_entry(native, 546, defs[prime.BODIES["fwdPlan"]], rust)
    return inventory + "\n".join(notes) + "\n"


def check_native(c, fft, words, vector, setup, rust):
    """Resolve both WHIR dispatch branches and all native cache callbacks."""
    check_build(c, VERIFY, includes=NATIVE_PATHS)
    notes = []
    butterfly, _ = helper(c, "pairVector", NATIVE_BODIES["pairVector"])
    packed.lower(c, butterfly, notes)
    unsafe = {543, 572, 574, 575, 576, 577, 578}
    defs, inventory = plan_inventory(c, rust, NATIVE_BODIES, "Native FFT and table cache.",
                                     unsafe)
    for i, j in [(497, 511), (499, 513), (501, 515), (560, 590)]:
        link_entry(fft, i, defs[j], rust)
    for i, j in [(157, "goldSub"), (526, "goldPlus"), (291, "goldCanon")]:
        link_entry(words, GOLD_BODIES[j], defs[i], rust)
    for i, j in [(576, "avxAdd"), (578, "avxSub")]:
        link_entry(vector, VECTORS[j], defs[i], rust, unsafe=True)
    link_entry(setup, ROOT_BODIES["planGenerate"], defs[666], rust)
    root = c.functions[594]
    view = foreign.declaration(c, rust, projected_source, root, path(root))
    link_entry(setup, ROOT_BODIES["planRoot"], view, rust)
    link_entry(fft, 564, view, rust)
    for caller, callback in [(606, 623), (613, 626), (620, 629), (632, 651)]:
        check_once(c, caller, 1, callback)
    check_closures(c, defs, [(612, 1, 625), (619, 1, 628), (633, 1, 653),
                             (634, 1, 655), (665, 1, 671)], set())
    for i in (245, 249, 250, 255, 256, 257, 258, 259, 260):
        fields = [] if i in {245, 250, 256, 257} else [(None, "&u32")]
        require([(v["name"], foreign.rust_type(c, v["ty"]))
                 for v in c.types[i]["kind"]["Struct"]] == fields, "review plan capture", i)
    check_plan_global(c, rust, 166, packed.PREFIX + "EPSILON",
                      "algebra/src/goldilocks/simd_avx512.rs", "const EPSILON: u64 = 0xFFFF_FFFF;")
    check_plan_global(c, rust, 167, "algebra::goldilocks::goldilocks_ntt::NTT_TABLE",
                      "algebra/src/goldilocks/goldilocks_ntt.rs",
                      "static NTT_TABLE: OnceLock<ArcSwap<Vec<(u32, Arc<Table>)>>> = OnceLock::new();")
    return inventory + "\n".join(notes) + "\n"


def check_compare(c, primary, words, rust):
    """Follow the release PartialEq::ne down to the lazy Goldilocks comparison."""
    check_build(c, VERIFY, includes=COMPARE_PATHS)
    defs, report = plan_inventory(c, rust, COMPARE,
                                  "Sextic comparisons. The fingerprints cover normalized ULLBC.",
                                  unsafe={447})
    link_entry(primary, 40, defs[40], rust)
    link_entry(words, GOLD_BODIES["goldEqual"], defs[398], rust)
    require(set(defs) == set(COMPARE.values()) | {398}, "unexpected comparison calls")
    ext = c.types[3]
    fields = [(v["name"], foreign.rust_type(c, v["ty"])) for v in ext["kind"]["Struct"]]
    require(path(ext) == EXT.split("<")[0] and fields == [("value", f"[{GOLD};6]")],
            "review sextic comparison layout")
    for name in ["extensionNe", "limbNe"]:
        ident = COMPARE[name]
        f, _ = helper(c, name, ident)
        require(all(foreign.rust_type(c, f.locals[i]["ty"]) == "bool" for i in (0, 3)),
                "expected Boolean negation", ident)
    for name, ident, slots, expected in [
        ("arraySpec", 385, [7, 8], "*const [" + GOLD + "]"),
        ("arraySpec", 385, [5, 6], "*const " + GOLD),
        ("sliceEq", 447, [1, 2, 9, 12], "*const " + GOLD),
        ("sliceEq", 447, [3, 4, 10, 13], "usize"),
    ]:
        f, _ = helper(c, name, ident)
        require(all(foreign.rust_type(c, f.locals[k]["ty"]) == expected for k in slots),
                "review comparison pointer geometry", name, slots)
    return report


def check_keccak(c, committed, rust):
    """Link the permutation body to its declaration in the commitment image."""
    check_build(c, commitment.ROOT, includes=keccak.PATHS)
    check_options(c, [339])
    keccak.graph(c, helper, resolve_call)
    check_plan_global(c, rust, 203, keccak.PREFIX + "RC", "pcs/src/utils/keccak_avx512.rs",
                      "const RC: [u64; 24] = [")
    defs, report = plan_inventory(c, rust, {k: v for k, v in keccak.BODIES.items() if v != 896},
                                  "Keccak-f[1600] and its intrinsic specializations.", keccak.UNSAFE)
    keccak.check_names(defs)
    link_entry(committed, 735, defs[735], rust, unsafe=True)
    link_entry(committed, 743, defs[743], rust, unsafe=True)
    return report


def check_commitment(c, primary, words, hashing, rust):
    """Check the base call and link its inputs and shared helpers to the verifier."""
    check_build(c, commitment.ROOT, includes=commitment.PATHS)
    commitment.inspect_graph(c, helper, resolve_call)
    commitment.layouts(c, primary, words, hashing)
    check_options(c, [i for i, d in enumerate(c.types)
                      if d and path(d) == "core::option::Option" and isinstance(d["kind"], dict)])
    for i, name, n in [(183, "RATE_BYTES", 136), (184, "RATE_WORDS", 17)]:
        check_constant(c, rust, i, "pcs::utils::keccak_avx512::" + name, "usize", (),
                       "pcs/src/utils/keccak_avx512.rs", f"const {name}: usize = {n};")
    defs, report = plan_inventory(c, rust, commitment.BODIES,
                                  "Projected base commitment and eight-lane SHAKE framing.",
                                  commitment.UNSAFE)
    check_method_arg(c, rust, defs, 500, 1, 501, "alloc::vec::impl::as_slice")
    check_closures(c, defs, commitment.CLOSURES, commitment.SHARED, suffixes=commitment.SUFFIXES)
    link_entry(primary, 168, defs[294], rust)
    link_entry(words, GOLD_BODIES["goldValue"], defs[330], rust)
    for i, name in [(192, "shakeNew"), (142, "shakeUpdate"), (145, "shakeReset"),
                    (52, "digestView"), (502, "shakeEight")]:
        link_entry(hashing, HASHES[name], defs[i], rust)
    link_entry(hashing, 401, defs[commitment.BODIES["absorbEight"]], rust, unsafe=True)
    return report


def check_reader(c, primary, words, algebra, rust):
    """Match decoder output and verification input, including the nested field order."""
    check_build(c, READER)
    defs, report = plan_inventory(c, rust, READERS, "Projected proof byte reader.")
    require(not unlinked_calls(c, list(READERS.values())), "review local reader calls")
    for i, j in [(1, 5), (10, 11), (19, 24), (31, 42), (22, 31)]:
        def description(crate, idx):
            ty = crate.types[idx]
            fields = [(f["name"], foreign.rust_type(crate, f["ty"]))
                      for f in ty["kind"]["Struct"]]
            return path(ty), fields
        require(description(c, i) == description(primary, j), "decoder layout mismatch", i, j)
    require(defs[0].inputs == ("&[u8]",) and
            defs[0].output == f"core::option::Option<{PREFIX}reduction::Proof>",
            "review decoder signature")
    check_options(c, [i for i, d in enumerate(c.types)
                      if d and path(d) == "core::option::Option" and isinstance(d["kind"], dict)])
    for i, d in enumerate(c.types):
        if d and path(d) == "core::ops::control_flow::ControlFlow":
            require([(v["name"], len(v["fields"]), v["discriminant"]["Scalar"]["Signed"])
                     for v in d["kind"]["Enum"]] ==
                    [("Continue", 1, ["Isize", "0"]), ("Break", 1, ["Isize", "1"])],
                    "review try branch", i)
    link_entry(words, GOLD_BODIES["goldNew"], defs[63], rust)
    link_entry(algebra, ALGEBRA["fieldRead"], defs[64], rust)
    return report


def check_gold(c, roots, rust):
    """Link the word-level bodies to all six arithmetic callers."""
    check_build(c, VERIFY, includes=GOLD_PATHS)
    defs = {}
    for name, i in GOLD_BODIES.items():
        f, d = helper(c, name, i)
        if name == "goldAsm":
            gold.check_source(c, d, rust)
            f = gold.lower(c, f)
        defs[i] = foreign.declaration(c, rust, projected_source, d, path(d),
                                      unsafe=(name == "goldAsm"))
        add_calls(c, rust, f, defs)
    entries = {
        "verify": {155: 160, 157: 162, 161: 166, 179: 184, 274: 198, 369: 413, 415: 209,
                   424: 322, 447: 206},
        "weights": {40: 184},
        "setup": {68: 184, 92: 322, 184: 206, 186: 160, 188: 413},
        "fft": {155: 160, 157: 162, 161: 166, 274: 198, 369: 413, 448: 206, 511: 208},
        "algebra": {160: 160, 196: 196, 198: 198, 206: 206, 208: 208, 209: 209, 285: 287,
                    318: 322, 427: 438, 480: 445, 481: 283},
        "vector": {206: 206, 209: 209, 318: 322},
    }
    for key, mapping in entries.items():
        caller = roots[key]
        for j, i in mapping.items():
            d = caller.functions[j]
            a = foreign.declaration(caller, rust, source, d, path(d))
            b = defs[i]
            require(a.definition == b.definition and a.inputs == b.inputs and a.output == b.output,
                    "Goldilocks entry mismatch", key, j, i)
    # The weight root uses a separate declaration number for the same base slice.
    views = []
    for key, i in [("weights", 12), ("algebra", ALGEBRA["fieldView"])]:
        caller = roots[key]
        d = caller.functions[i]
        v = foreign.declaration(caller, rust, projected_source, d, path(d))
        views.append((v.definition, v.inputs, v.output))
    require(views[0] == views[1], "weight field view mismatch")
    for i, name, fields in [
        (4, GOLD, [(None, "u64")]),
        (144, gold.MODULUS + "GoldilocksModulus", []),
        (159, "algebra::extension::helper::field_to_array::closure", []),
    ]:
        d = c.types[i]
        require(path(d) == name and
                [(v["name"], foreign.rust_type(c, v["ty"])) for v in d["kind"]["Struct"]] == fields,
                "review Goldilocks layout", i)
    check_closures(c, defs, [(319, 0, 435)], set(), suffixes={435: f"::call_mut<{GOLD},6>"})
    for i, j, name, line in [
        (127, 482, "EPSILON", "const EPSILON: u64 = (1 << 32) - 1;"),
        (134, 498, "P", "pub const P: u64 = 0xFFFF_FFFF_0000_0001;"),
    ]:
        g = c.mod["global_decls"][i]
        init, args = g["value"]["kind"]["Call"]
        d = c.functions[j]
        span = d["item_meta"]["span"]["data"]
        file = c.mod["files"][span["file_id"]]["name"]["Local"]
        require(not args and init["kind"] == {"Fun": {"Regular": j}} and
                path(g) == path(d) == gold.MODULUS + name and foreign.rust_type(c, g["ty"]) == "u64"
                and file == "algebra/src/modulus/goldilocks/mod.rs" and
                (rust / file).read_text().splitlines()[span["beg"]["line"]-1].strip() == line,
                "review Goldilocks constant", i)
    lines = ["# Generated by scripts/check-hayate-projected-source.py.",
             "# Goldilocks arithmetic, including the x86-64 ADD and SBB shim."]
    for i, d in sorted(defs.items()):
        unsafe = "unsafe " if c.functions[i]["signature"]["is_unsafe"] else ""
        signature = f"{i} {unsafe}{d.definition}({', '.join(d.inputs)}) -> {d.output}"
        lines.append(signature + (f" sha256={d.digest}" if d.digest else ""))
    return "\n".join(lines) + "\n"


def check_hash(c, primary, weight, setup, rust):
    """Link all three roots to the same SHAKE wrappers in the release profile."""
    check_build(c, VERIFY, includes=HASH_PATHS)
    d = c.functions[401]
    require(path(d) == "pcs::utils::keccak_avx512::shake256_8x", "review SHAKE SIMD entry")
    defs = {401: foreign.declaration(c, rust, projected_source, d, path(d), unsafe=True)}
    for name, ident in HASHES.items():
        f, d = helper(c, name, ident)
        defs[ident] = foreign.declaration(c, rust, projected_source, d, path(d))
        add_calls(c, rust, f, defs)
    names = ["shakeNew", "shakeUpdate", "shakeReset", "digestView", "shakeEight"]
    for caller, entries in [(primary, [86, 87, 90, 29, 322]), (weight, [15, 17, 18, 32, 69]),
                            (setup, [54, 55, 67])]:
        for entry, name in zip(entries, names):
            d = caller.functions[entry]
            a = foreign.declaration(caller, rust, source, d, path(d))
            b = defs[HASHES[name]]
            require(a.definition == b.definition and a.inputs == b.inputs and a.output == b.output,
                    "hash entry mismatch", entry, name)
    closure = "impl::hash_8x::closure"
    for i, name, field, ty in [
        (1, "Digest512", None, "[u8;64]"),
        (64, "Shake256Hash", "inner", "digest::core_api::wrapper::CoreWrapper<sha3::Shake256Core>"),
        (194, closure, None, "&[&[u8];8]"),
        (195, closure + "#1", None, "&[[u8;64];8]"),
        (196, closure + "#2", None, "&[&[u8];8]"),
    ]:
        d = c.types[i]
        components = d["kind"]["Struct"]
        require(path(d) == "pcs::utils::hash::" + name and
                [(f["name"], foreign.rust_type(c, f["ty"])) for f in components] == [(field, ty)],
                "review hash layout", i)
    check_closures(c, defs, [(400, 1, 441), (404, 0, 443), (403, 0, 445)], set())
    lines = ["# Generated by scripts/check-hayate-projected-source.py.",
             "# Hash calls, monomorphized signatures and available implementation hashes."]
    for i, d in sorted(defs.items()):
        unsafe = "unsafe " if c.functions[i]["signature"]["is_unsafe"] else ""
        signature = f"{i} {unsafe}{d.definition}({', '.join(d.inputs)}) -> {d.output}"
        lines.append(signature + (f" sha256={d.digest}" if d.digest else ""))
    return "\n".join(lines) + "\n"


def check_vectors(c, algebra, rust):
    """Link both SIMD entries and the scalar tail across independent extractions."""
    check_build(c, VERIFY, includes=VECTOR_PATHS)
    calls, defs, notes = set(VECTORS.values()), {}, []
    for name, i in VECTORS.items():
        f, _ = helper(c, name, i)
        packed.lower(c, f, notes)
        for j in reachable(f):
            end = f.blocks[j]["terminator"]["kind"]
            if "Call" in end:
                kind = end["Call"]["call"]["func"]["Regular"]["kind"]
                require("Fun" in kind, "review vector dispatch", name, j)
                calls.add(resolve_call(c, kind))
    safe = {78, 79, 206, 209, 291, 318, 322, 323, 325, 440, 441, 551, 553, 554, 555,
            608, 623, 642}
    for i in sorted(calls):
        d = c.functions[i]
        defs[i] = foreign.declaration(c, rust, projected_source, d, path(d), unsafe=i not in safe)
    for name, i in VECTORS.items():
        f, _ = helper(c, name, i)
        add_calls(c, rust, f, defs)
    for i, j, unsafe in [(327, 327, True), (570, 535, True), (325, 325, False)]:
        d = algebra.functions[j]
        b = foreign.declaration(algebra, rust, projected_source, d, path(d), unsafe=unsafe)
        a = defs[i]
        require(a.definition == b.definition and a.inputs == b.inputs and a.output == b.output,
                "SIMD entry mismatch", i, j)
        if not unsafe:
            require(a.digest == b.digest, "scalar tail mismatch")
    check_options(c, (58, 213))
    require(path(c.types[200]) == packed.X8, "vector register type")
    reg = packed.X8
    for i, name, fields, types in [
        (31, "core::ops::range::Range", ["start", "end"], ["usize"] * 2),
        (92, "core::ops::range::RangeFrom", ["start"], ["usize"]),
        (201, packed.PREFIX + "Ext6Acc192x8", ["u0", "u1", "u2", "w0", "w1", "w2"],
         [f"[{reg};6]"] * 3 + [f"[{reg};5]"] * 3),
        (224, packed.PREFIX + "dot_base_ext6_avx512::closure", [None] * 5,
         [f"&[{reg};6]"] * 3 + ["&" + reg] * 2),
    ]:
        d = c.types[i]
        components = d["kind"]["Struct"]
        require(path(d) == name and [f["name"] for f in components] == fields and
                [foreign.rust_type(c, f["ty"]) for f in components] == types,
                "review SIMD layout", i)
    check_closures(c, defs, [(623, 0, 642)], set())
    for ident, name, ty, filename, line in [
        (134, packed.PREFIX + "EPSILON", "u64", "goldilocks/simd_avx512.rs",
         "const EPSILON: u64 = 0xFFFF_FFFF;"),
        (135, "algebra::modulus::goldilocks::P", "u64", "modulus/goldilocks/mod.rs",
         "pub const P: u64 = 0xFFFF_FFFF_0000_0001;"),
        (136, packed.PREFIX + "ext6_dot_avx512::TILE", "usize", "goldilocks/simd_avx512.rs",
         "const TILE: usize = 1 << 20;"),
    ]:
        g = c.mod["global_decls"][ident]
        fn, args = g["value"]["kind"]["Call"]
        d = c.functions[fn["kind"]["Fun"]["Regular"]]
        span = d["item_meta"]["span"]["data"]
        file = c.mod["files"][span["file_id"]]["name"]["Local"]
        require(not args and path(g) == path(d) == name and foreign.rust_type(c, g["ty"]) == ty
                and file == "algebra/src/" + filename and
                (rust / file).read_text().splitlines()[span["beg"]["line"]-1].strip() == line,
                "review vector constant", name)
    lines = ["# Generated by scripts/check-hayate-projected-source.py.",
             "# AVX-512 and pointer operations with their target features assumed.", *notes]
    for i, d in sorted(defs.items()):
        unsafe = "unsafe " if i not in safe else ""
        signature = f"{i} {unsafe}{d.definition}({', '.join(d.inputs)}) -> {d.output}"
        lines.append(signature + (f" sha256={d.digest}" if d.digest else ""))
    return "\n".join(lines) + "\n"


def independent(c, rust, root, group, validate):
    """Each additional root has its own Charon type, function and global IDs."""
    check_build(c, root)
    defs = {}
    helpers = group | DOMAINS if root == "reduction::setup" else group
    for name, ident in helpers.items():
        f, decl = helper(c, name, ident)
        defs[ident] = foreign.declaration(c, rust, projected_source, decl, path(decl))
        add_calls(c, rust, f, defs)
    # The None path invokes the benchmark constructor. Material.provided
    # supplies Some and Material.validate_path follows the other edge.
    outside = {(SETUP["loadSetup"], 2, 12, PREFIX + "reduction::impl::new")} \
        if root == "reduction::setup" else set()
    require(unlinked_calls(c, list(group.values())) == outside,
            "review local calls for", root)
    validate(c, rust, defs)
    return render_helpers(c, group), call_inventory(c, defs)


def render(file, rust=ROOT.parent / "HasteBoots"):
    c = projected_crate(file)
    check_build(c, VERIFY)
    v, decl = routine(c, VERIFY)
    w, accessor = routine(c, "reduction::weights::impl::values")
    check_signature(c, decl, accessor)
    check_local_calls(c, [decl["def_id"], accessor["def_id"]])
    check_sampling(c, rust)
    calls = inventory(c, rust, v)
    content = [
        "module",
        "public import FormalProof4FHE.HasteBoots.HayateRustUllbc",
        "",
        "@[expose] public section",
        "-- Generated by scripts/check-hayate-projected-source.py from Charon ULLBC.",
        "namespace " + NAMESPACE,
        "open HayateRustUllbc",
        "",
        "set_option maxRecDepth 24000",
        "set_option maxHeartbeats 8000000",
        "",
        "def values : Body := " + ullbc.body(c, w, accessor),
        "",
        "def verify : Body := " + ullbc.body(c, v, decl),
        "",
        "end " + NAMESPACE,
        "",
    ]
    return "\n".join(content), len(reachable(v)), calls


def check_file(path, fresh, write):
    if write:
        path.write_text(fresh)
        return
    current = path.read_text()
    if current != fresh:
        diff = difflib.unified_diff(current.splitlines(), fresh.splitlines(),
                                    fromfile=path.name, tofile="fresh extraction")
        print("\n".join(line[:200] for _, line in zip(range(14), diff)))
        raise RuntimeError(f"stale projected verifier artifact: {path.name}")


def check_shake(folder):
    """Compare the proved scalar code with hashlib at input and output boundaries."""
    # Exercise all lanes of the existing Rust 8-way test patterns, then
    # squeeze past both the original and joint verifier prefix limits.
    rows = [(b"", 0), (b"abc", 1), (b"abc", 64)]
    for size in (0, 1, 7, 8, 64, 128, 134, 135, 136, 137, 271, 272, 273, 1108, 2500):
        for lane, take in enumerate((64, 127, 135, 136, 137, 271, 272, 273)):
            rows.append((bytes((lane * 131 + i * 17 + 5) % 256 for i in range(size)), take))
    for words in (1536, 8192):
        rows.append((bytes(range(64)), words * 8 + 17))
    driver = folder / "CheckSHAKE.lean"
    driver.write_text("""import FormalProof4FHE.HasteBoots.HayateSwitchSpongeKeccakReference
open FormalProof4FHE.HasteBoots.HayateSwitch.Source.Sponge.Keccak.Reference

def main (args : List String) : IO Unit := do
  let input ← IO.FS.readBinFile args.head!
  let mut start := 0
  let mut result := ByteArray.empty
  for pair in args.drop 1 do
    let [size, take] := pair.splitOn "," | throw (IO.userError "invalid length pair")
    let stop := start + size.toNat!
    let data := (input.extract start stop).data.toList.map UInt8.toFin
    for byte in squeeze data take.toNat! do
      result := result.push byte.val.toUInt8
    start := stop
  if start != input.size then throw (IO.userError "unused input")
  (← IO.getStdout).write result
""")
    inputs = folder / "shake-inputs.bin"
    inputs.write_bytes(b"".join(msg for msg, _ in rows))
    shapes = [f"{len(msg)},{take}" for msg, take in rows]
    output = subprocess.run(["lake", "env", "lean", "--run", str(driver), str(inputs), *shapes],
                            cwd=ROOT, stdout=subprocess.PIPE)
    require(output.returncode == 0, "Lean SHAKE256 test failed", output.stdout.decode(errors="replace"))
    actual = output.stdout
    start = 0
    for i, (msg, take) in enumerate(rows):
        stop = start + take
        require(actual[start:stop] == hashlib.shake_256(msg).digest(take),
                "SHAKE256 reference mismatch", i, len(msg), take)
        start = stop
    require(start == len(actual), "unexpected output after last SHAKE256 test")
    print(f"Compared {len(rows)} Lean SHAKE256 results with hashlib ({start} bytes).")


def check_lean(folder):
    base = "FormalProof4FHE.HasteBoots.HayateSwitch"
    modules = [base + name for name in (
        "CreateSecurity", "WideSpecial", "DotScalar", "PackedAccumulate", "PackedFinish",
        "MixedDot", "CheckedDot", "BaseSelect", "BaseList", "CoeffOps", "CoeffCast",
        "ShakeReturn", "WordsOps", "ReaderDecode", "PrimeForward", "PrimeStored",
        "CodeCommitRows", "CodeCommitLeaves", "CodeCommitTree", "CodeCommitLayers", "CodeCommitHash",
        "CodeCommitTagged", "CodeShakeSqueeze", "CodeShakeWide",
        "CodePrimeNew", "CodePrimeInit", "CodePrimeRoot", "CodePrimeDiv", "CodePrimeGate",
        "CodePrimeExponent", "CodePrimeSearch", "CodePrimeWideMul", "CodePrimeWidePlus",
        "CodePrimeDivide", "BuildDivider", "BuildPrime", "BuildRoot",
        "BuildNew", "CommitGenerate",
        "CommitWriter",
        "CommitBase",
        "CommitLeafBatch",
        "CommitOriginal",
        "CommitSecurity",
        "WeightSponge",
        "WeightKeccak",
        "SpongeKeccakReference",
        "SpongeKeccakAccept")]
    subprocess.run(["lake", "build", *modules], cwd=ROOT, check=True)
    check_shake(folder)
    funcs = [NAMESPACE + "." + fn for fn in (
        "checked_iff", "preflight_iff", "Model.start_eq", "Model.columns_iff",
        "Model.refines", "Model.realizes", "Model.runs_iff", "Model.request_iff",
        "Model.bytes_iff", "Model.exact_cursor",
        "Linked.nextTerm_eq", "Linked.initialResidual_eq", "Linked.runChunk_eq",
        "Linked.assemble_eq", "Linked.flatWeighted", "Linked.batchDraw_eq",
        "Linked.engine_eq", "Linked.runs_iff", "Linked.request_iff",
        "Linked.bytes_iff", "Linked.exact_cursor", "Code.mutate_eval",
        "Transcript.bind_eq", "Transcript.pack_eq", "Transcript.fields_eq",
        "Transcript.absorb_eq", "Transcript.start_eq", "Transcript.words_eq",
        "Transcript.query_eq", "Linked.openTape_eq", "Sampling.word_eq",
        "Sampling.candidate_eq", "Sampling.scan_eq", "Sampling.element_eq",
        "Sampling.series_eq", "Sampling.draw_eq", "Sampling.mask_eq",
        "Sampling.indices_eq", "Linked.pointDraw_eq", "Linked.coeffDraw_eq",
        "Linked.indexDraw_eq", "Linked.drawWrite_eq", "Linked.challengeWrite_eq",
        "Columns.one_base", "Columns.one_ext", "Columns.values_eq",
        "Linked.observed_eq", "Linked.auth_eq", "Linked.openRead_eq",
        "Merkle.parent_bytes", "Merkle.emit_parent", "Merkle.traverse",
        "Merkle.levels", "Merkle.guards", "Merkle.total",
        "Merkle.accepts_iff", "Merkle.verify_eq", "Merkle.backend_eq",
        "Linked.schedule_shape", "Hashing.eight", "Hashing.full_loop",
        "Hashing.groups_eq", "Hashing.one_eq", "Hashing.step_eq",
        "Hashing.chunk_symbols", "Hashing.one_lane", "Hashing.filled",
        "Hashing.chunk_path", "Hashing.leaves_eq", "Hashing.verify_eq",
        "Linked.sparse_iff", "Linked.eight_width", "Lanes.project_eq",
        "Lanes.equal_eq", "Lanes.all_eq", "Lanes.capture_table",
        "Lanes.test_eq", "Lanes.run_eq", "Linked.terminal_eq",
        "Linked.laneWrite_eq", "Orbit.stage_fits", "Orbit.masked_eq",
        "Orbit.window_eq", "Orbit.atValue_eq", "Orbit.reorder_eq",
        "Orbit.transform_eq", "Orbit.apply_eq", "Orbit.sum_eq",
        "Orbit.project_eq", "Orbit.encode_eq", "Orbit.encode_law",
        "Model.expand_coords", "Expansion.final_coeff", "Expansion.init",
        "Expansion.Round.step", "Expansion.execute_eq", "Linked.table_return",
        "Linked.expandRead_eq", "Binary.power_eq", "Accum.factors_eq",
        "Accum.append_eq", "Accum.Input.sampled_eq", "Accum.Input.zipped_eq",
        "Accum.win_eq", "Accum.cyclic", "Accum.generate_eq",
        "Accum.Update.scale_tensors", "Accum.Update.scale_powers", "Accum.Update.new_terms",
        "Accum.Update.execute_eq", "Linked.updateAt_eq", "Linked.addWrite_eq",
        "Chunk.Job.apply_eq", "Chunk.invoke_eq", "Chunk.parallel_eq",
        "Chunk.fold_eq", "Shrink.Work.explicit_path", "Shrink.Work.power_rows",
        "Shrink.Work.term_rows", "Shrink.Work.execute_eq", "Shrink.drained_eq",
        "Shrink.terms_eq", "Shrink.powers_eq", "Shrink.execute_eq",
        "Linked.shrinkAt_eq", "Linked.shrinkWrite_eq", "Finish.Worker.execute_eq",
        "Finish.Worker.invoke_eq", "Finish.flatten_chunks", "Finish.series_eq",
        "Finish.collect_eq", "Finish.scratch", "Finish.Work.expand",
        "Finish.Work.all_terms", "Finish.Work.map_chunks", "Finish.Work.all_sums",
        "Finish.Work.execute_eq", "Finish.execute_eq", "Linked.finishAt_eq",
        "Linked.finishRead_eq", "Linked.borrowed_top", "Linked.owned_next",
        "Weight.width_eq", "Weight.pack_eq", "Weight.encode_eq",
        "Weight.header_eq", "Weight.scalar_eq", "Weight.init_eq",
        "Weight.Batch.invoke_eq", "Weight.blocks_split", "Weight.workers_eq",
        "Weight.parallel_eq", "Weight.append_rest", "Weight.compute_eq",
        "Weight.execute_eq", "Linked.weights_eq", "Linked.prepareFrame_eq",
        "Material.profile_eq", "Material.count_eq", "Material.file_iff",
        "Material.checked_eq", "Material.checked_iff", "Material.select_role",
        "Material.next_eq", "Material.collect_eq", "Material.plan_eq",
        "Material.pack_eq", "Material.stage_path", "Material.stages_path",
        "Material.window_path", "Material.build_eq", "Material.expected_tag",
        "Material.load_eq", "Material.load_iff", "Material.error_iff",
        "Material.scope", "Material.recover_stage", "Material.read_back",
        "Material.recovered_exact", "Linked.installedFrame_eq", "Linked.loadedRuns_iff",
        "Linked.acceptsFile_iff", "Creation.parts", "Creation.fill_eq",
        "Creation.terminate", "Creation.request_path", "Creation.test_path",
        "Creation.reject_path", "Creation.write_path", "Creation.scan_path",
        "Creation.pass", "Creation.completes", "Creation.sound",
        "Creation.create_eq", "Creation.sample_sound", "Creation.sample_complete",
        "Creation.emits_iff", "Creation.issued_iff", "Creation.issued_file",
        "Creation.issued_ae", "Creation.loads", "Creation.issued_measurable",
        "Creation.trial_eq", "Creation.uniform", "Domains.searched",
        "Domains.available", "Domains.table_root", "Domains.squared",
        "Domains.cached_word", "Domains.lookup_eq", "Domains.cache_independent",
        "Domains.squares_eq", "Domains.checked_eq", "Domains.values",
        "Domains.before_root", "Domains.checked_path", "Domains.schedule",
        "Domains.first_eq", "Domains.build_eq", "Dif.searched",
        "Dif.primitive", "Dif.square", "Dif.stage_root",
        "Dif.fetched", "Dif.independent", "Dif.reverse_eq",
        "Dif.words_eq", "Dif.native_eq", "Dif.difference",
        "Dif.query_eq", "Dif.query_live", "Dif.matched",
        "Dif.cache_hit", "Dif.stop", "Dif.Powers.compute_eq",
        "Dif.Powers.twiddles", "Dif.Exponent.power_eq", "Dif.Buffers.executed",
        "Dif.Buffers.overwrite", "Dif.Lanes.Task.step", "Dif.Lanes.Task.run_eq",
        "Dif.Lanes.Task.lanes_eq", "Dif.Lanes.Task.executed", "Dif.step_layer",
        "Dif.Complete.peel", "Dif.Sweep.Stage.action_eq", "Dif.Sweep.Stage.visit_eq",
        "Dif.Sweep.Visitor.all", "Dif.Sweep.Visitor.run_eq", "Dif.Base.run",
        "Dif.Base.fallback_eq", "Dif.Serial.extend", "Dif.Serial.full",
        "Dif.Serial.large", "Dif.Serial.small", "Dif.Serial.loop",
        "Dif.Serial.run_eq", "Dif.Serial.chunk_eq", "Dif.Parallel.Sparse.step",
        "Dif.Parallel.Sparse.run_eq", "Dif.Parallel.Sparse.tile", "Dif.Parallel.Dense.step",
        "Dif.Parallel.Dense.run_eq", "Dif.Parallel.scatter_eq", "Dif.Parallel.schedule_eq",
        "Dif.Parallel.order_independent", "Dif.Parallel.bulk_dense", "Dif.Parallel.bulk_sparse",
        "Dif.Parallel.bulk_serial", "Dif.Parallel.tiles_eq", "Dif.Parallel.tiled_layer",
        "Dif.Parallel.zeros_next", "Dif.Parallel.Limits.tiled", "Dif.Parallel.Limits.smaller",
        "Dif.Top.setup", "Dif.Top.Round.branch", "Dif.Top.Round.many",
        "Dif.Top.Round.few", "Dif.Top.Exit.run", "Dif.Top.one",
        "Dif.Top.loop", "Dif.Top.staged_eq", "Dif.Top.choose",
        "Dif.Top.call_staged", "Dif.Top.run_eq", "Dif.stage_supported",
        "Dif.evaluate", "Dif.bit_order", "Dif.returned",
        "Dif.transform_eq", "Orbit.fft_eq", "Arithmetic.plus_run",
        "Arithmetic.scale_run", "Arithmetic.merge_run", "Arithmetic.finish_run",
        "Arithmetic.calls_eq", "Arithmetic.product_field", "Arithmetic.product_run",
        "Arithmetic.product_value", "Arithmetic.special_run", "Arithmetic.extension_run",
        "Arithmetic.assign_run", "Arithmetic.value_eq", "Arithmetic.times_eq",
        "Arithmetic.timesAssign_eq", "Arithmetic.initial_run", "Arithmetic.MultiplyAccumulate.storeU",
        "Arithmetic.MultiplyAccumulate.storeW", "Arithmetic.MultiplyAccumulate.Job.through", "Arithmetic.MultiplyAccumulate.Job.result",
        "Arithmetic.accumulate_run", "Arithmetic.finalize_run", "Arithmetic.sumRows_run",
        "Arithmetic.addRow_value", "Arithmetic.Dot.machine_eq", "Arithmetic.Dot.Task.enter",
        "Arithmetic.Dot.Task.beginTile", "Arithmetic.Dot.Task.step", "Arithmetic.Dot.Task.loop",
        "Arithmetic.Dot.Task.finish", "Arithmetic.Dot.Task.tile", "Arithmetic.Dot.Task.all",
        "Arithmetic.Dot.Task.scalar_run", "Packed.addition_run", "Packed.subtraction_run",
        "Packed.canon_run", "Packed.full_run", "Packed.full_value",
        "Packed.kernel_product", "Packed.kernel_reduce", "Packed.multiply_run",
        "Packed.reduce_run", "Packed.reduced_value", "Packed.carry_get",
        "Packed.addProduct_get", "Packed.addProduct_value", "Packed.mac_run",
        "Packed.mac_value", "Packed.gather_run", "Packed.gather_slice",
        "Packed.columns_run", "Packed.hsum_run", "Packed.horizontal_value",
        "Packed.hsum_value", "Packed.initial_run", "Packed.read_pack",
        "Packed.Diagonals.storeU", "Packed.Diagonals.storeW", "Packed.Diagonals.applyU",
        "Packed.Diagonals.applyW", "Packed.Diagonals.Job.direct", "Packed.Diagonals.Job.wrapped",
        "Packed.Diagonals.Job.folded", "Packed.Diagonals.Job.through", "Packed.Diagonals.Job.result",
        "Packed.terms_value", "Packed.empty_ok", "Packed.Represents.next",
        "Packed.Represents.bounded", "Packed.accumulate_run", "Packed.accumulate_value",
        "Packed.Output.actual_eq", "Packed.Output.same_iff", "Packed.Output.collapse_value",
        "Packed.Output.result_value", "Packed.Output.cycle", "Packed.Output.through",
        "Packed.Output.done", "Packed.Output.finish_run", "Packed.Output.finish_value",
        "Packed.Tile.tail_run", "Packed.Tile.actual_eq", "Packed.Tile.Task.main_eq",
        "Packed.Tile.Task.remainder", "Packed.Tile.Task.step", "Packed.Tile.Task.loop",
        "Packed.Tile.Task.part", "Packed.Tile.Task.joined", "Packed.Tile.Task.summed",
        "Packed.Tile.Task.scalar", "Packed.Tile.Task.exit", "Packed.Tile.Task.tile",
        "Packed.Tile.Task.all", "Packed.Tile.Task.run_value", "Packed.Tile.Task.vector_scalar",
        "Packed.Tile.Task.choice_value", "Packed.Tile.Task.select_run", "Packed.Tile.Task.specialized_run",
        "Packed.Tile.Task.extension_run", "Packed.Tile.Task.extension_value", "Packed.Tile.Task.raw_dot",
        "Packed.Mixed.entry_run", "Packed.Mixed.generate_run", "Packed.Mixed.coord",
        "Packed.Mixed.scaled_value", "Packed.Mixed.Holds.next", "Packed.Mixed.Holds.reduced_value",
        "Packed.Mixed.Holds.output", "Packed.Mixed.actual_eq", "Packed.Mixed.put_eq",
        "Packed.Mixed.engine_eq", "Packed.Mixed.Task.groups_fit", "Packed.Mixed.Task.six",
        "Packed.Mixed.Task.group", "Packed.Mixed.Task.finish", "Packed.Mixed.Task.through",
        "Packed.Mixed.Task.vector", "Packed.Mixed.Task.lookup_eq", "Packed.Mixed.Task.step",
        "Packed.Mixed.Task.remaining", "Packed.Mixed.Task.run_value", "Packed.Mixed.Task.raw_dot",
        "Arithmetic.represented_dot", "Arithmetic.checkedDot_eq", "Arithmetic.width_fit",
        "Model.dotRows_run", "Model.dotWeights_run", "Model.targets_run",
        "Model.point_run", "Model.weight_run", "Linked.coefficient_fit",
        "Chunk.sourceVM_eq", "Expansion.sourceVM_eq", "Finish.sourceVM_eq",
        "Accum.Update.sourceVM_eq", "Shrink.sourceVM_eq", "Arithmetic.BaseDot.add_run",
        "Arithmetic.BaseDot.done_run", "Arithmetic.BaseDot.Task.read_weight", "Arithmetic.BaseDot.Task.step_total",
        "Arithmetic.BaseDot.Task.step_run", "Arithmetic.BaseDot.Exact.left", "Arithmetic.BaseDot.Exact.right",
        "Arithmetic.BaseDot.Exact.finish", "Arithmetic.BaseDot.Task.sum_lt", "Arithmetic.BaseDot.Task.advance_exact",
        "Arithmetic.BaseDot.store", "Arithmetic.BaseDot.Task.apply_step", "Arithmetic.BaseDot.Task.store_step",
        "Arithmetic.BaseDot.Task.column_run", "Arithmetic.BaseDot.Task.six", "Arithmetic.BaseDot.Task.iteration",
        "Arithmetic.BaseDot.Task.all", "Arithmetic.BaseDot.Task.rows_run", "Arithmetic.BaseDot.lane",
        "Arithmetic.BaseDot.view", "Arithmetic.BaseDot.finish_run", "Arithmetic.BaseDot.view_run",
        "Arithmetic.BaseDot.Task.result_value", "Arithmetic.BaseDot.Task.vector_eq", "Arithmetic.BaseDot.Task.bound",
        "Arithmetic.BaseDot.Task.choose", "Arithmetic.BaseDot.Task.sextic", "Arithmetic.BaseDot.Task.short",
        "Arithmetic.BaseDot.Task.packed", "Arithmetic.BaseDot.Task.select_run", "Arithmetic.Coeff.visit_run",
        "Arithmetic.Coeff.map_run", "Arithmetic.Coeff.scale_run", "Arithmetic.Coeff.scale_value",
        "Arithmetic.Coeff.merge_value", "Arithmetic.Coeff.update_eq", "Arithmetic.Coeff.lane",
        "Arithmetic.Coeff.six", "Arithmetic.Coeff.sum_run", "Arithmetic.Coeff.sum_value",
        "Arithmetic.Coeff.write_sum", "Arithmetic.Coeff.write_scale", "Arithmetic.Coeff.write_sum_value",
        "Arithmetic.Coeff.write_scale_value", "Arithmetic.Coeff.lift_value", "Arithmetic.Coeff.zero_run",
        "Arithmetic.Coeff.one_run", "Arithmetic.Coeff.zero_value", "Arithmetic.Coeff.one_value",
        "Arithmetic.Coeff.read_ok", "Arithmetic.Coeff.read_error", "Arithmetic.Coeff.view_eq",
        "Arithmetic.Coeff.binary_eq", "Arithmetic.Coeff.scale_eq", "Arithmetic.Coeff.source_eq",
        "Arithmetic.BaseDot.Task.decline", "Arithmetic.BaseDot.Task.dispatch", "Arithmetic.BaseDot.Task.check_run",
        "Arithmetic.BaseDot.Task.begin_zip", "Arithmetic.BaseDot.Task.next_pair", "Arithmetic.BaseDot.Task.mult_pair",
        "Arithmetic.BaseDot.Task.add_pair", "Arithmetic.BaseDot.Task.zip_step", "Arithmetic.BaseDot.Task.updated_value",
        "Arithmetic.BaseDot.Task.exit_zip", "Arithmetic.BaseDot.Task.shortcut", "Arithmetic.BaseDot.Task.zip_all",
        "Arithmetic.BaseDot.Task.wrapper_run", "Arithmetic.BaseDot.Task.extension_value", "Arithmetic.BaseDot.Task.raw_dot",
        "Arithmetic.BaseDot.compute_eq", "Columns.step_eq", "Columns.accumulate_eq",
        "Columns.zipped_width", "FieldArray.view_vector", "FieldArray.view_custom",
        "FieldArray.generate_eq", "Sampling.read_coefficients", "Sampling.fromBase_eq",
        "Finish.Worker.sourceVM_eq", "Accum.sourceVM_eq", "Shake.view_eq",
        "Shake.start_eq", "Shake.append_eq", "Shake.finish_eq",
        "Shake.equal_eq", "Shake.pack_eq", "Shake.single_eq",
        "Shake.check_eq", "Shake.many_eq", "Shake.fallback_eq",
        "Shake.collect_eq", "Shake.simd_eq", "Shake.raw_eq",
        "Shake.start_path", "Shake.packed_path", "Shake.wrap_path",
        "Shake.fallback_path", "Shake.run_eq", "Shake.execute_eq",
        "Shake.backend_eq", "Shake.borrow_eq", "Weight.Batch.vm_eq",
        "Words.correction_eq", "Words.add_word", "Words.add_eq",
        "Words.sub_word", "Words.sub_eq", "Words.sbb_eq",
        "Words.asm_word", "Words.carry_eq", "Words.top_eq",
        "Words.upper_eq", "Words.product_bound", "Words.product_eq",
        "Words.corrected_eq", "Words.shim_eq", "Words.finish",
        "Words.reduce_eq", "Words.mul_word", "Words.bin_eq",
        "Words.word_val", "Words.calls_eq", "Words.long_eq",
        "Words.assign_eq", "Words.binary_eq", "Words.write_eq",
        "Words.new_eq", "Words.zero_eq", "Words.one_eq",
        "Words.canon_eq", "Words.convert_eq", "Words.value_eq",
        "Words.equal_eq", "Words.lane", "Words.row_eq",
        "Words.make_eq", "Words.source_eq", "Serialize.unpack_eq",
        "Serialize.value", "Serialize.value_eq", "Serialize.lift_eq",
        "Serialize.coeffs", "Serialize.extension", "Serialize.word_eq",
        "Serialize.opening_eq", "Hashing.message_eq", "Model.observe_normalized",
        "Weight.chunks_lift", "Weight.serial_lift", "Arithmetic.Coeff.assigned_eq",
        "Words.Op.field_eq", "Words.binary_field", "Words.write_field",
        "Words.value_field", "Words.equal_field", "Words.lift_eq",
        "Words.fieldSource_eq", "Binary.sourceVM_eq", "Material.sourcePackVM_eq",
        "Material.sourceBuildVM_eq", "Orbit.sourceVM_eq", "Dif.sourceFields_eq",
        "Dif.Exponent.sourceVM_eq", "Dif.Serial.sourceVM_eq", "Dif.Parallel.sourceMachine_eq",
        "Words.wordNeg_eq", "Words.goldNeg_eq", "Words.fieldNeg_eq",
        "Domains.sourceFields_eq", "Plans.unpack_table", "Plans.size_eq",
        "Plans.create_eq", "Plans.generate_eq", "Plans.rootOf_table",
        "Plans.roots_test", "Plans.tables_test", "Plans.consumed_le",
        "Plans.walk_eq", "Plans.find_eq", "Plans.cloned_eq",
        "Plans.mapped_eq", "Plans.search_eq", "Plans.initRoots_eq",
        "Plans.recover_eq", "Plans.opened_eq", "Plans.guarded_eq",
        "Plans.continue_eq", "Plans.acquire", "Plans.read_roots",
        "Plans.read_tables", "Plans.looked", "Plans.root_hit",
        "Plans.retained_path", "Plans.saved", "Plans.retained_hit",
        "Plans.temporary", "Plans.fetch_observed", "Plans.fetch_eq",
        "Plans.success_iff", "Plans.successful", "Domains.loaded",
        "Domains.rootAt_eq", "Plans.Tables.getOrInit_eq", "Plans.Tables.copy_eq",
        "Plans.Tables.compare_eq", "Plans.Tables.test_eq", "Plans.Tables.recheck",
        "Plans.Tables.proposal_eq", "Plans.Tables.commit_eq", "Plans.Tables.committed",
        "Plans.Tables.stale", "Plans.Tables.read_eq", "Plans.Tables.opened",
        "Plans.Tables.checked", "Plans.Tables.prepare_eq", "Plans.Tables.enter",
        "Plans.Tables.lookup_first", "Plans.Tables.lookup_second", "Plans.Tables.get_response",
        "Plans.Tables.returned", "Plans.Tables.hit", "Plans.Tables.second_return",
        "Plans.Tables.retry", "Plans.Tables.stopped", "Plans.Tables.miss",
        "Plans.Tables.get_eq", "Plans.Tables.get_iff", "Dif.tableView_eq",
        "Native.unpack_eq", "Native.cast_eq", "Native.read_cells",
        "Native.initial", "Native.current", "Native.update",
        "Native.enter", "Native.bound", "Native.convert",
        "Native.check_write", "Native.write", "Native.step",
        "Native.loop", "Native.chunk_eq", "Native.words_array",
        "Native.prefix_eq", "Native.asWord_raw", "Native.valid",
        "Native.normalized_eq", "Native.preserved", "Native.canonicalize_eq",
        "Native.words_list", "Native.integer_eq", "Native.execute_eq",
        "Native.forward_eq", "Dif.Base.clean_eq", "Dif.Serial.executeTransform_eq",
        "Butterfly.read_cells", "Butterfly.initial", "Butterfly.lane",
        "Butterfly.update", "Butterfly.load_eq", "Butterfly.store_eq",
        "Butterfly.Task.enter", "Butterfly.Task.footprint", "Butterfly.Task.advance",
        "Butterfly.Task.load_left", "Butterfly.Task.load_right", "Butterfly.Task.loads",
        "Butterfly.Task.add", "Butterfly.Task.write_left", "Butterfly.Task.sub",
        "Butterfly.Task.write_right", "Butterfly.Task.step", "Butterfly.Task.loop",
        "Butterfly.Task.no_tail", "Butterfly.Task.done", "Butterfly.Task.vector_eq",
        "Butterfly.Task.choose", "Butterfly.Task.selected", "Butterfly.Task.execute_eq",
        "Butterfly.onWords_eq", "Butterfly.write_eq", "Butterfly.run_eq",
        "Butterfly.serial", "Compare.limb_eq", "Compare.same_step",
        "Compare.value_eq", "Compare.enter", "Compare.bound",
        "Compare.call", "Compare.increment", "Compare.match_step",
        "Compare.mismatch", "Compare.loop", "Compare.slice_eq",
        "Compare.spec_eq", "Compare.arrayEq_eq", "Compare.extensionEq_eq",
        "Compare.extensionNe_eq", "Compare.different_eq", "Linked.compare_eq",
        "Reader.read_limb", "Reader.read_scalar", "Reader.packed_eq",
        "Reader.empty", "Reader.count_branch", "Reader.short",
        "Reader.width2", "Reader.width4", "Reader.width8",
        "Reader.reject", "Reader.refCount", "Reader.fits",
        "Reader.count_eq", "Reader.digest_eq", "Reader.word_eq",
        "Reader.mapM_map", "Reader.collect_eq", "Reader.read_vec",
        "Reader.roundtrip", "Reader.count_length", "Reader.blank",
        "Reader.write", "Reader.collect_buf", "Reader.fromSlice_eq",
        "Reader.finish_eq", "Reader.total", "Reader.Field.count_call",
        "Reader.Field.enter", "Reader.Field.miss", "Reader.Field.rejected",
        "Reader.Field.wrong", "Reader.Field.start", "Reader.Field.advance",
        "Reader.Field.call", "Reader.Field.bounds", "Reader.Field.save",
        "Reader.Field.failed", "Reader.Field.leave", "Reader.Field.result",
        "Reader.Field.loop", "Reader.Field.decoded", "Reader.field_eq",
        "Reader.read_pair", "Reader.Pair.enter", "Reader.Pair.right",
        "Reader.Pair.result", "Reader.Pair.missing", "Reader.pair_eq",
        "Reader.hash_agrees", "Reader.word_agrees", "Reader.field_agrees",
        "Reader.pair_agrees", "Reader.grow", "Reader.Lists.count_call",
        "Reader.Lists.enter", "Reader.Lists.miss", "Reader.Lists.rejected",
        "Reader.Lists.start", "Reader.Lists.step", "Reader.Lists.advance",
        "Reader.Lists.call", "Reader.Lists.prepare", "Reader.Lists.save",
        "Reader.Lists.failed", "Reader.Lists.leave", "Reader.Lists.result",
        "Reader.Lists.loop", "Reader.Lists.codec", "Reader.vector_eq",
        "Reader.vector_agrees", "Reader.digests_agree", "Reader.symbols_agree",
        "Reader.pairs_agree", "Reader.fields_agree", "Reader.read_round",
        "Reader.load_eq", "Reader.Round.enter", "Reader.Round.get_pairs",
        "Reader.Round.get_symbols", "Reader.Round.get_digests", "Reader.Round.no_fields",
        "Reader.Round.no_pairs", "Reader.Round.no_symbols", "Reader.Round.no_digests",
        "Reader.Round.returned", "Reader.read_product", "Reader.round_eq",
        "Reader.round_agrees", "Reader.rounds_agree", "Reader.read_proof",
        "Reader.Proof.enter", "Reader.Proof.get_rounds", "Reader.Proof.get_table",
        "Reader.Proof.no_roots", "Reader.Proof.no_rounds", "Reader.Proof.no_table",
        "Reader.Proof.trailing", "Reader.Proof.returned", "Reader.Proof.all",
        "Reader.finished", "Reader.decode_eq", "Reader.decode_iff",
        "Reader.decode_encode", "Reader.decode_trailing", "Reader.submission_eq",
        "Linked.engine_flat", "Linked.installedRuns_iff", "Prime.xor_top",
        "Prime.valid_bits", "Prime.biased", "Prime.plus_eq",
        "Prime.minus_eq", "Prime.xor_eq", "Prime.masked_eq",
        "Prime.andnot_eq", "Prime.signedGT_eq", "Prime.broadcast_eq",
        "Prime.left_eq", "Prime.right_eq", "Prime.blend_eq",
        "Prime.greater_bits", "Prime.greater_eq", "Prime.Wide.swap_mod",
        "Prime.Wide.small_bound", "Prime.Wide.expansion", "Prime.Wide.mask",
        "Prime.Wide.lo_eq", "Prime.Wide.hi_eq", "Prime.Wide.exact_low",
        "Prime.Wide.exact_high", "Prime.read_token", "Prime.Wide.split",
        "Prime.Wide.upper", "Prime.Wide.lower", "Prime.Wide.compose",
        "Prime.Wide.return_eq", "Prime.Wide.run_eq", "Prime.comparison_eq",
        "Prime.services_eq", "Prime.source_eq", "Prime.sum_eq",
        "Prime.diff_eq", "Prime.valid_neg", "Prime.neg_eq",
        "Prime.sum_exact", "Prime.diff_exact", "Prime.plus_return",
        "Prime.minus_return", "Prime.Reduce.middle", "Prime.Reduce.upper",
        "Prime.Reduce.valid_top", "Prime.Reduce.corrected", "Prime.Reduce.middle_term",
        "Prime.Reduce.valid_second", "Prime.Reduce.valid_sum", "Prime.Reduce.last",
        "Prime.Reduce.enter", "Prime.Reduce.split_mid", "Prime.Reduce.split_high",
        "Prime.Reduce.correction", "Prime.evaluate", "Prime.Reduce.combine",
        "Prime.Reduce.comparison_step", "Prime.Reduce.exit", "Prime.Reduce.complete",
        "Prime.times_return", "Prime.Scalar.plus_eq", "Prime.Scalar.minus_eq",
        "Prime.Scalar.half_eq", "Prime.Scalar.enter", "Prime.Scalar.branch",
        "Prime.Scalar.borrow", "Prime.Scalar.keep", "Prime.Scalar.add_middle",
        "Prime.Scalar.end_product", "Prime.Scalar.whole", "Prime.Scalar.times_eq",
        "Prime.eta4", "Prime.Gather.permute2_eq", "Prime.Gather.permute1_eq",
        "Prime.Gather.interleave2_eq", "Prime.Gather.interleave1_eq", "Prime.decode_word",
        "Prime.decode_pack", "Prime.scalar_eq", "Prime.packed_eq",
        "Prime.packed_times", "Prime.packed_plus", "Prime.packed_minus",
        "Prime.single_times", "Prime.single_plus", "Prime.single_minus",
        "Prime.unique_step", "Prime.writes.unique", "Prime.invoke_eq",
        "Prime.invoke_iff", "Prime.DoneAt.after", "Prime.DoneAt.finish",
        "Prime.chunk_eq", "Prime.read1", "Prime.store1",
        "Prime.read8", "Prime.store8", "Prime.read4",
        "Prime.two_left", "Prime.two_right", "Prime.store4",
        "Prime.Pass.upto_begin", "Prime.Pass.upto_end", "Prime.Pass.zero",
        "Prime.Pass.next", "Prime.Pass.final_pos", "Prime.Pass.fits",
        "Prime.Pass.upto_read", "Prime.Pass.upto_write", "Prime.Pass.upto_step",
        "Prime.Pass.read_left", "Prime.Pass.read_right", "Prime.Pass.write_left",
        "Prime.Pass.write_right", "Prime.Pass.step_left", "Prime.Pass.step_right",
        "Prime.Tail.enough", "Prime.Tail.lane_pair", "Prime.Tail.two_output",
        "Prime.Tail.one_output", "Prime.Tail.output_eq", "Prime.Tail.bounds",
        "Prime.Tail.load8", "Prime.Tail.save8", "Prime.Tail.cast_four",
        "Prime.Tail.cast_swap", "Prime.Tail.permute_pair", "Prime.Tail.select",
        "Prime.Tail.permute", "Prime.Tail.fetch", "Prime.Tail.separate",
        "Prime.Tail.do_times", "Prime.Tail.do_plus", "Prime.Tail.do_minus",
        "Prime.Tail.reassemble", "Prime.Tail.cast_out", "Prime.Tail.publish",
        "Prime.Tail.step", "Prime.Tail.visit", "Prime.Tail.exhausted",
        "Prime.Tail.complete", "Prime.Tail.index", "Prime.Tail.zipped_eq",
        "Prime.Tail.prepare", "Prime.Tail.run", "Prime.Loop.size",
        "Prime.Loop.chunk_zip", "Prime.Loop.take_group", "Prime.Loop.split_at",
        "Prime.Loop.exhausted", "Prime.Loop.lane_count", "Prime.Loop.lane_zip",
        "Prime.Loop.enter", "Prime.Loop.choose", "Prime.Loop.leave",
        "Prime.Loop.bounds", "Prime.Loop.fetch", "Prime.Loop.store",
        "Prime.Loop.read_eq", "Prime.Loop.read_low", "Prime.Loop.read_high",
        "Prime.Loop.write_low", "Prime.Loop.write_high", "Prime.Loop.product",
        "Prime.Loop.pair_eq", "Prime.Loop.old_left", "Prime.Loop.old_right",
        "Prime.Loop.load", "Prime.Loop.multiply", "Prime.Loop.plus",
        "Prime.Loop.minus", "Prime.Loop.publish", "Prime.Loop.step",
        "Prime.Loop.walk", "Prime.Loop.group", "Prime.Loop.visit",
        "Prime.Loop.whole", "Prime.window_length", "Prime.window_read",
        "Prime.window_words", "Prime.patch_inside", "Prime.patch_outside",
        "Prime.patch_window", "Prime.window_patch", "Prime.patch_twice",
        "Prime.window_left", "Prime.window_right", "Prime.patch_halves",
        "Prime.Schedule.positions", "Prime.Schedule.stage_pairs", "Prime.Node.multiple",
        "Prime.Node.full", "Prime.Node.groups8", "Prime.Node.cap_lt",
        "Prime.Node.small", "Prime.Node.positive", "Prime.Node.size",
        "Prime.Node.end_le", "Prime.Node.index_lt", "Prime.Node.equations",
        "Prime.Node.valid", "Prime.Node.depth_lt", "Prime.Node.first_scale",
        "Prime.Node.first_start", "Prime.Node.first_size", "Prime.Node.scale_lt",
        "Prime.Node.start_lt", "Prime.Node.shift_eq", "Prime.Node.next_scale",
        "Prime.Node.next_start", "Prime.Node.next_size", "Prime.Node.step_scalar",
        "Prime.Node.step_four", "Prime.Node.tail_count", "Prime.Node.main",
        "Prime.Node.branch", "Prime.Node.select_twiddles", "Prime.Node.advance",
        "Prime.Node.sweep", "Prime.Node.after_update", "Prime.Node.bottom_scalar",
        "Prime.Node.switch", "Prime.Node.bottom_four", "Prime.Node.complete",
        "Prime.Node.enter", "Prime.Node.breadth_eq", "Prime.Node.vectorize",
        "Prime.Node.wrap_eq", "Prime.Node.bottom_eq", "Prime.Node.depth_enter",
        "Prime.Node.depth_branch", "Prime.Node.cutoff", "Prime.Node.half_size",
        "Prime.Node.parent_index", "Prime.Node.children", "Prime.Node.child_valid",
        "Prime.Node.increments", "Prime.Node.stage_view", "Prime.Node.lower_view",
        "Prime.Node.upper_view", "Prime.Node.join", "Prime.Node.large_start",
        "Prime.Node.large_stage", "Prime.Node.split_parent", "Prime.Node.first_call",
        "Prime.Node.second_call", "Prime.Node.parent", "Prime.Node.execute",
        "Prime.Node.normal", "Prime.Plan.package_eq", "Prime.Plan.detect_eq",
        "Prime.Plan.threshold_eq", "Prime.Plan.kernel_eq", "Prime.Plan.length_eq",
        "Prime.Plan.compare", "Prime.Plan.solinas", "Prime.Plan.choose",
        "Prime.Plan.call", "Prime.Plan.run_eq", "Prime.loadWord_eq",
        "Prime.collect_eq", "Prime.root_valid", "Prime.forward_eq",
        "Prime.feature_independent", "Native.feature_independent", "Prime.Fast.store_eq",
        "Prime.Fast.restore_eq", "Prime.Fast.ignores_tail", "Prime.Fast.fast_call",
        "Prime.Fast.direct_call", "Prime.Fast.vectorize_eq", "Prime.forward_table",
        "Prime.stored_eq", "Native.valid_raw", "Dif.read_cells",
        "Dif.Serial.plus_eq", "Dif.Serial.minus_eq", "Dif.Serial.hit",
        "Dif.Serial.prior", "Dif.Serial.later", "Dif.Serial.sum",
        "Dif.Serial.sub", "Dif.Serial.congr_native", "Dif.Serial.prepare",
        "Dif.Serial.odd", "Dif.Serial.lookup", "Dif.Serial.short",
        "Dif.Serial.split_result", "Dif.Serial.divide", "Dif.Serial.add_sub",
        "Dif.Serial.odd_path", "Dif.Serial.increment", "Dif.Serial.to_base",
        "Dif.Serial.copied", "Dif.Serial.tail", "Dif.Serial.from_copy",
        "Build.adc_eq", "Build.mulCarry_eq", "Build.fullPlus_eq",
        "Build.wideTimes_eq", "Build.maximum_eq", "Build.join_eq",
        "Build.window_eq", "Build.join_prior", "Build.divideWide_eq",
        "Build.wrapPlus_eq", "Build.top_eq", "Build.wrapTimes_eq",
        "Build.rem_eq", "Build.readDivisor_eq", "Build.build_eq",
        "Build.rem_product", "Build.times_eq", "Build.run_eq",
        "Build.Returns.use", "Build.Returns.start", "Build.Returns.after",
        "Build.Returns.done", "Build.Power.test", "Build.Power.finish",
        "Build.Power.odd", "Build.Power.accumulate", "Build.Power.skip",
        "Build.Power.square", "Build.Power.repeat_eq", "Build.exp_eq",
        "Build.word_eq", "Build.times_nat", "Build.exp_nat",
        "Build.sub_one", "Build.Round.guard", "Build.Round.step",
        "Build.Round.next", "Build.Round.no", "Build.Round.yes",
        "Build.Round.chain", "Build.Round.entry", "Build.Round.unit",
        "Build.Round.negative", "Build.Round.iterate", "Build.Round.one",
        "Build.Round.neg", "Build.Round.result", "Build.Round.check_eq",
        "Build.correct", "Build.initialized", "Build.pass",
        "Build.Gate.trials", "Build.Gate.half", "Build.Gate.last",
        "Build.Gate.factor", "Build.Gate.follow", "Build.Gate.base2",
        "Build.Gate.base3", "Build.Gate.base5", "Build.Gate.base7",
        "Build.Gate.base11", "Build.Gate.base13", "Build.Gate.base17",
        "Build.Gate.base19", "Build.Gate.base23", "Build.Gate.base29",
        "Build.Gate.base31", "Build.Gate.base37", "Build.Gate.check_eq",
        "Build.Output.use", "Build.Output.after", "Build.stopped",
        "Build.project_eq", "Build.Output.start", "Build.Order.enter",
        "Build.Order.half", "Build.Order.last", "Build.Order.factor",
        "Build.Order.split_eq", "Build.Nonresidue.enter", "Build.Nonresidue.guard",
        "Build.Nonresidue.probe", "Build.Nonresidue.advance", "Build.Nonresidue.someValue",
        "Build.Nonresidue.noneValue", "Build.Nonresidue.search", "Build.Nonresidue.pick_eq",
        "Build.Sqrt.Stage.guard", "Build.Sqrt.Stage.step", "Build.Sqrt.Stage.stop",
        "Build.Sqrt.Stage.hit", "Build.Sqrt.Stage.again", "Build.Sqrt.Stage.branch",
        "Build.Sqrt.Stage.scan", "Build.Sqrt.shift_lt", "Build.Sqrt.shift_eq",
        "Build.Sqrt.Stage.valid", "Build.Sqrt.Stage.update", "Build.Sqrt.Stage.zero",
        "Build.Sqrt.Stage.one", "Build.Sqrt.Stage.enter", "Build.Sqrt.Stage.trivialRoot",
        "Build.Sqrt.Stage.found", "Build.Sqrt.Stage.exhausted", "Build.Sqrt.Stage.run_loop",
        "Build.Sqrt.enter", "Build.Sqrt.execute_eq", "Build.count_pow",
        "Build.factor", "Build.first", "Build.pick_gold",
        "Build.construct_eq", "Build.sqrt_lt", "Build.Root.test_pow",
        "Build.Root.start", "Build.Root.test", "Build.Root.body",
        "Build.Root.step", "Build.Root.reject", "Build.Root.abortRun",
        "Build.Root.done", "Build.Root.chain", "Build.Root.find_eq",
        "Build.Root.find_zero", "Build.array_zero", "Build.set_eq",
        "Build.left_set", "Build.right_set", "Build.reverse_eq",
        "Build.index_eq", "Build.Twiddle.Context.fits", "Build.Twiddle.degree",
        "Build.Twiddle.enter", "Build.Twiddle.Context.guard", "Build.Twiddle.Context.check",
        "Build.Twiddle.Context.write", "Build.Twiddle.Context.minus_eq", "Build.Twiddle.Context.address",
        "Build.Twiddle.Context.zero", "Build.Twiddle.Context.neg", "Build.Twiddle.Context.next",
        "Build.Twiddle.Context.pass", "Build.Twiddle.Context.exit", "Build.Twiddle.Context.fill",
        "Build.Twiddle.generate_eq", "Build.Capture.invoke_eq", "Build.Capture.test",
        "Build.Capture.overflow", "Build.all_indices", "Build.collect_eq",
        "Build.Read.word_eq", "Build.Read.double_eq", "Build.Read.big_eq",
        "Build.Read.divider_eq", "Build.Read.maps", "Build.Read.vector_eq",
        "Build.Read.indices_eq", "Build.Read.array_eq", "Build.root_eq",
        "Build.Read.planOf_eq", "Build.Read.decode_eq", "Build.NewPlan.size",
        "Build.NewPlan.small", "Build.NewPlan.probe", "Build.NewPlan.overflow",
        "Build.NewPlan.unwrap", "Build.NewPlan.miss", "Build.NewPlan.enter",
        "Build.NewPlan.rejected", "Build.NewPlan.assertion", "Build.NewPlan.Params.allocate",
        "Build.NewPlan.Params.first_bound", "Build.NewPlan.Params.first_set", "Build.NewPlan.Params.second_bound",
        "Build.NewPlan.Params.second_set", "Build.NewPlan.Params.iter", "Build.NewPlan.Params.read",
        "Build.NewPlan.Params.exhausted", "Build.NewPlan.Params.yield_word", "Build.NewPlan.Params.store",
        "Build.NewPlan.Params.fill", "Build.NewPlan.Params.powers", "Build.NewPlan.Arrays.attach",
        "Build.NewPlan.Arrays.exp_inv", "Build.NewPlan.Arrays.invert", "Build.NewPlan.Arrays.shoup_eq",
        "Build.NewPlan.Arrays.constants", "Build.NewPlan.Arrays.reverse", "Build.NewPlan.Arrays.empty",
        "Build.NewPlan.Arrays.finish", "Build.NewPlan.Arrays.result", "Build.NewPlan.initialized_gold",
        "Build.NewPlan.root_bound", "Build.NewPlan.assembled", "Build.NewPlan.successful",
        "Build.NewPlan.attempt_eq", "Plans.readRoot_eq", "Commit.crop_eq",
        "Commit.array_congr", "Commit.collect_eq", "Commit.copy_inside",
        "Commit.copy_before", "Commit.pad_eq", "Commit.sub_eq",
        "Commit.depth_eq", "Commit.size_eq", "Commit.init_eq",
        "Commit.initial_eq", "Commit.readLast", "Commit.checkedIndex",
        "Commit.fetched", "Commit.lastSlot_eq", "Commit.Layout.start",
        "Commit.Layout.finish", "Commit.Layout.nonempty", "Commit.Layout.room",
        "Commit.Layout.fits", "Commit.Layout.next", "Commit.Layout.within",
        "Commit.Layout.earlier", "Commit.Layout.parents_eq", "Commit.Layout.prepared",
        "Commit.Layout.extended", "Commit.Layout.result", "Commit.Walk.borrow_eq",
        "Commit.Walk.split_eq", "Commit.Walk.lo_eq", "Commit.Walk.width_eq",
        "Commit.Walk.half_eq", "Commit.Walk.dest_eq", "Commit.Walk.stop_eq",
        "Commit.Walk.index", "Commit.Walk.divided", "Commit.Walk.dispatch",
        "Commit.Walk.asInput", "Commit.Walk.update_eq", "Commit.Walk.invoked",
        "Commit.Walk.stored", "Commit.Walk.back", "Commit.Walk.pass",
        "Commit.Walk.loop", "Commit.Walk.enter", "Commit.Walk.leave",
        "Commit.Walk.run_eq", "Commit.Grow.measure", "Commit.Grow.dimensions",
        "Commit.Grow.prepare", "Commit.Grow.replace", "Commit.Grow.fill",
        "Commit.Grow.view", "Commit.Grow.read", "Commit.Grow.build_eq",
        "Commit.Tree.new_eq", "Commit.Tree.fill_eq", "Commit.Tree.complete_eq",
        "Commit.Node.scalar_eq", "Commit.Node.group_eq", "Commit.Node.unwrap_eq",
        "Commit.Node.wrap_eq", "Commit.Node.Dispatch.prepare", "Commit.Node.Dispatch.dispatch",
        "Commit.Node.Dispatch.result", "Commit.Node.packed_eq", "Commit.Node.single_write",
        "Commit.Node.narrow_eq", "Commit.Node.Eight.load", "Commit.Node.Eight.applyBatch",
        "Commit.Node.Eight.write", "Commit.Node.wide_eq", "Commit.Node.two_inputs",
        "Commit.Node.one_eq", "Commit.Node.sixteen", "Commit.Node.at_parent",
        "Commit.Node.eight_eq", "Commit.Node.execute_eq", "Commit.Node.writer_correct",
        "Commit.Rows.row_eq", "Commit.Rows.matrix_eq", "Commit.Rows.encode_eq",
        "Commit.Rows.executeRow_eq", "Commit.Rows.fit", "Commit.Rows.crop_crop",
        "Commit.Rows.lanes_eq", "Commit.Rows.checked", "Commit.Rows.mismatch",
        "Commit.Rows.prepared", "Commit.Rows.mapped_eq", "Commit.Rows.finish_eq",
        "Commit.Rows.base_eq", "Commit.Leaf.reserve_eq", "Commit.Leaf.create_eq",
        "Commit.Leaf.buffers_eq", "Commit.Leaf.clear", "Commit.Leaf.append",
        "Commit.Leaf.scalar_eq", "Commit.Leaf.Work.bound", "Commit.Leaf.Work.empty",
        "Commit.Leaf.Work.snoc", "Commit.Leaf.Work.full", "Commit.Leaf.Work.start",
        "Commit.Leaf.Work.next", "Commit.Leaf.Work.cleared", "Commit.Leaf.Work.tagged",
        "Commit.Leaf.Work.indexed", "Commit.Leaf.Work.width", "Commit.Leaf.Work.first",
        "Commit.Leaf.Work.opened", "Commit.Leaf.Work.select", "Commit.Leaf.Work.fetch",
        "Commit.Leaf.Work.value", "Commit.Leaf.Work.extend", "Commit.Leaf.Work.read",
        "Commit.Leaf.Work.rows_read", "Commit.Leaf.Work.back", "Commit.Leaf.Work.column",
        "Commit.Leaf.batchHash_eq", "Commit.Leaf.Work.initial", "Commit.Leaf.Work.more",
        "Commit.Leaf.Work.hash_eq", "Commit.Leaf.Work.filled", "Commit.Leaf.Work.hashing",
        "Commit.Leaf.Work.copied", "Commit.Leaf.Work.batch_eq", "Commit.Leaf.output_eq",
        "Commit.Leaf.parallel_eq", "Commit.Oracle.first", "Commit.Oracle.checked",
        "Commit.Oracle.prepared", "Commit.Oracle.filled", "Commit.Oracle.allocate",
        "Commit.Oracle.generate", "Commit.Oracle.assembled", "Commit.Oracle.execute_eq",
        "Commit.Rows.canonical", "Commit.Rows.valid", "Commit.Rows.perform_eq",
        "Commit.Rows.root_eq", "Commit.Rows.root_iff", "Sponge.byte_octet",
        "Sponge.replace_grid", "Sponge.region_eq", "Sponge.copy_eq",
        "Sponge.patch_same", "Sponge.patch_other", "Sponge.through",
        "Sponge.more", "Sponge.exhausted", "Sponge.Squeeze.enter",
        "Sponge.Squeeze.pick", "Sponge.Squeeze.pointer", "Sponge.Squeeze.cast",
        "Sponge.Squeeze.stored", "Sponge.Squeeze.openWord", "Sponge.Squeeze.lane",
        "Sponge.Squeeze.write", "Sponge.Squeeze.pane_start", "Sponge.Squeeze.pane_step",
        "Sponge.Squeeze.lanes", "Sponge.Squeeze.exitWord", "Sponge.Squeeze.pane_end",
        "Sponge.Squeeze.wordLoop", "Sponge.Squeeze.lookup", "Sponge.Squeeze.prepare",
        "Sponge.Squeeze.openRow", "Sponge.Squeeze.choose", "Sponge.Squeeze.closeRow",
        "Sponge.Squeeze.checked", "Sponge.Squeeze.slice_eq", "Sponge.Squeeze.ranged",
        "Sponge.Squeeze.bounds", "Sponge.Squeeze.converted", "Sponge.Squeeze.copied",
        "Sponge.Squeeze.result_start", "Sponge.Squeeze.result_step", "Sponge.Squeeze.result_end",
        "Sponge.Squeeze.emit", "Sponge.Squeeze.row", "Sponge.Squeeze.lanes_out",
        "Sponge.Squeeze.finish", "Sponge.Squeeze.returned", "Sponge.Squeeze.last",
        "Sponge.Squeeze.both", "Sponge.Squeeze.run_eq", "Sponge.Squeeze.extract_eq",
        "Sponge.permute_eq", "Sponge.squeeze_eq", "Sponge.output_eq",
        "Sponge.Fits.nil", "Sponge.Fits.values_ok", "Sponge.Fits.patch_eq",
        "Sponge.Fits.place_eq", "Sponge.Fits.selected", "Sponge.Tag.enter",
        "Sponge.Tag.take", "Sponge.Tag.first", "Sponge.Tag.writeTag",
        "Sponge.Tag.writeLevel", "Sponge.Tag.addressRange", "Sponge.Tag.indexWrite",
        "Sponge.Tag.headerWritten", "Sponge.Tag.rangeLeft", "Sponge.Tag.borrowLeft",
        "Sponge.Tag.checkLeft", "Sponge.Tag.copyLeft", "Sponge.Tag.writeLeft",
        "Sponge.Tag.rangeRight", "Sponge.Tag.borrowRight", "Sponge.Tag.checkRight",
        "Sponge.Tag.copyRight", "Sponge.Tag.writeRight", "Sponge.Tag.endRange",
        "Sponge.Tag.separator", "Sponge.Tag.highBit", "Sponge.Tag.row",
        "Sponge.Tag.length", "Sponge.Tag.filled", "Sponge.Tag.fill_other",
        "Sponge.Tag.good", "Sponge.Tag.constructed", "Sponge.region_word",
        "Sponge.working_start", "Sponge.working_step", "Sponge.load_end",
        "Sponge.replace_vec", "Sponge.replace_packed", "Sponge.pad_length",
        "Sponge.output_lane", "Sponge.step_lane", "Sponge.concrete_zero",
        "Sponge.Tag.startWords", "Sponge.Tag.startLanes", "Sponge.Tag.nextLane",
        "Sponge.Tag.checkLane", "Sponge.Tag.sliceLane", "Sponge.Tag.readLane",
        "Sponge.Tag.storeLane", "Sponge.Tag.lane", "Sponge.Tag.lanes",
        "Sponge.Tag.gather", "Sponge.Tag.store", "Sponge.Tag.absorbed_start",
        "Sponge.Tag.absorbed_step", "Sponge.Tag.word", "Sponge.Tag.words",
        "Sponge.Tag.permutation", "Sponge.Tag.output", "Sponge.Tag.last",
        "Sponge.Tag.combined", "Sponge.Tag.run_eq", "Sponge.Tag.execute_eq",
        "Sponge.Tag.pad_eq", "Sponge.Tag.readWord", "Sponge.Tag.absorbed_lane",
        "Sponge.Tag.result_eq", "Sponge.Tag.hash_eq", "Sponge.Tag.concrete_eq",
        "Sponge.Tag.pairAt_eq", "Sponge.Tag.adapter_correct", "Sponge.Tag.concrete_correct",
        "Sponge.Symbolic.strip_pad", "Sponge.Symbolic.assemble_eq", "Sponge.Symbolic.extract_eq",
        "Sponge.Symbolic.operand_mix", "Sponge.Symbolic.zero", "Sponge.Symbolic.absorb",
        "Sponge.Symbolic.read", "Sponge.Symbolic.finish", "Sponge.Symbolic.hash_eq",
        "Sponge.Symbolic.tagged_correct", "Commit.Rows.originalRoot_iff", "Commit.Rows.concrete_iff",
        "Sponge.Wide.enter", "Sponge.Wide.startLanes", "Sponge.Wide.nextLane",
        "Sponge.Wide.checkLane", "Sponge.Wide.sliceDirect", "Sponge.Wide.slicePadded",
        "Sponge.Wide.sliceLane", "Sponge.Wide.readLane", "Sponge.Wide.storeLane",
        "Sponge.Wide.laneStep", "Sponge.Wide.lanes", "Sponge.Wide.gather",
        "Sponge.Wide.fetch", "Sponge.Wide.combine", "Sponge.Wide.store",
        "Sponge.Wide.untouched", "Sponge.Wide.nextWord", "Sponge.Wide.word",
        "Sponge.Wide.words", "Sponge.Wide.lane_eq", "Sponge.Wide.test",
        "Sponge.Wide.continueLoop", "Sponge.Wide.continueState", "Sponge.Wide.direct",
        "Sponge.Wide.Tail.bound", "Sponge.Wide.stopLoop", "Sponge.Wide.selectRow",
        "Sponge.Wide.checkRow", "Sponge.Wide.destination", "Sponge.Wide.checkSource",
        "Sponge.Wide.readSuffix", "Sponge.Wide.copySuffix", "Sponge.Wide.rowCopy",
        "Sponge.Wide.toggle_eq", "Sponge.Wide.checkMarker", "Sponge.Wide.mark",
        "Sponge.Wide.writeLast", "Sponge.Wide.writeRow", "Sponge.Wide.pad_byte",
        "Sponge.Wide.changed", "Sponge.Wide.fill_fits", "Sponge.Wide.fill_other",
        "Sponge.Wide.clean", "Sponge.Wide.good", "Sponge.Wide.paddedWord",
        "Sponge.Wide.allRows", "Sponge.Wide.toWords", "Sponge.Wide.prepare",
        "Sponge.Wide.permutation", "Sponge.Wide.output", "Sponge.Wide.last",
        "Sponge.Wide.endPath", "Sponge.Wide.entries_eq", "Sponge.Wide.directWord",
        "Sponge.Wide.direct_eq", "Sponge.Wide.suffix_eq", "Sponge.Wide.cost_succ",
        "Sponge.Wide.path", "Sponge.Wide.target_zero", "Sponge.Wide.allBlocks",
        "Sponge.Wide.args_eq", "Sponge.Wide.run_eq", "Sponge.Wide.execute_eq",
        "Sponge.Wide.concrete_eq", "Sponge.Wide.uniform", "Sponge.Wide.batch_eq",
        "Sponge.Wide.eight_eq", "Sponge.Wide.representable", "Sponge.Wide.leafMessages",
        "Sponge.Wide.firstLength", "Sponge.Wide.uniformLeaves", "Sponge.Wide.leafBatch",
        "Commit.Rows.executed_iff", "Commit.Rows.sponge_iff", "Commit.Rows.submitted_iff",
        "Sponge.backend_eq", "Sponge.engine_eq", "Sponge.lift_eq",
        "Weight.Batch.vmKernel_eq", "Weight.Batch.current_zero", "Weight.Batch.current_end",
        "Weight.Batch.index_eq", "Weight.Batch.current_step", "Weight.Batch.key_size",
        "Weight.Batch.first_size", "Weight.Batch.uniform", "Weight.Batch.wide_hash",
        "Weight.Batch.kernel_eq", "Weight.Batch.kernel_result", "Sponge.Keccak.bit",
        "Sponge.Keccak.xor_bits", "Sponge.Keccak.chi_bits", "Sponge.Keccak.offsets_eq",
        "Sponge.Keccak.constants_eq", "Sponge.Keccak.length_constants", "Sponge.Keccak.rc_fits",
        "Sponge.Keccak.decode_encode", "Sponge.Keccak.encode_decode", "Sponge.Keccak.rotated_eq",
        "Sponge.Keccak.shuffle_eq", "Sponge.Keccak.inverse_eq", "Sponge.Keccak.zero_mix",
        "Sponge.Keccak.initialization_eq", "Sponge.Keccak.cells_eq", "Sponge.Keccak.advance_eq",
        "Sponge.Keccak.truth_eq", "Sponge.Keccak.xor3_eq", "Sponge.Keccak.choose_eq",
        "Sponge.Keccak.enter", "Sponge.Keccak.take", "Sponge.Keccak.exhausted",
        "Sponge.Keccak.observe", "Sponge.Keccak.parities", "Sponge.Keccak.differences",
        "Sponge.Keccak.move0", "Sponge.Keccak.move1", "Sponge.Keccak.move2",
        "Sponge.Keccak.move3", "Sponge.Keccak.move4", "Sponge.Keccak.rotated_state",
        "Sponge.Keccak.installed_eq", "Sponge.Keccak.lane_next", "Sponge.Keccak.broadcast_eq",
        "Sponge.Keccak.iota", "Sponge.Keccak.write0", "Sponge.Keccak.write1",
        "Sponge.Keccak.write2", "Sponge.Keccak.write3", "Sponge.Keccak.write4",
        "Sponge.Keccak.finish", "Sponge.Keccak.store_all", "Sponge.Keccak.iteration",
        "Sponge.Keccak.rounds_succ", "Sponge.Keccak.lane_fold", "Sponge.Keccak.lane_final",
        "Sponge.Keccak.tail_fold", "Sponge.Keccak.init", "Sponge.Keccak.path",
        "Sponge.Keccak.all_rounds", "Sponge.Keccak.run_eq", "Sponge.Keccak.eval_eq",
        "Sponge.Keccak.word_eq", "Sponge.Keccak.repack_eq", "Sponge.Keccak.service_eq",
        "Sponge.Keccak.install_eq", "Sponge.Keccak.tagged_vm", "Sponge.Keccak.wide_vm",
        "Sponge.Keccak.tagged_eq", "Sponge.Keccak.wide_eq", "Sponge.Keccak.tagged_hash",
        "Sponge.Keccak.wide_hash", "Sponge.Keccak.batch_eq", "Sponge.Keccak.eight_eq",
        "Sponge.Keccak.adapter_eq", "Sponge.Keccak.adapted", "Sponge.Keccak.eight_hash",
        "Sponge.Keccak.api_eq", "Sponge.Keccak.api_flat", "Sponge.Keccak.dispatcher_eq",
        "Sponge.Keccak.representable", "Sponge.Keccak.commitment_iff", "Sponge.Keccak.anchored_iff",
        "Sponge.Keccak.verified_iff", "Sponge.Keccak.committed_iff", "Weight.Batch.keccak_result",
        "Weight.Batch.keccak_hash", "Sponge.Keccak.finish_state", "Sponge.Keccak.page_zero",
        "Sponge.Keccak.page_next", "Sponge.Keccak.digest_eq", "Sponge.Keccak.word_bytes",
        "Sponge.Keccak.word_value", "Sponge.Keccak.word_eq_stream", "Sponge.Keccak.first",
        "Sponge.Keccak.feed_eq", "Sponge.Keccak.hash_eq", "Sponge.Keccak.draws_eq",
        "Sponge.Keccak.fields", "Sponge.Keccak.readPrefix_eq", "Sponge.Keccak.drawn",
        "Sponge.Keccak.sorted", "Weight.Batch.complete", "Weight.Batch.execute_eq",
        "Weight.Batch.via_eq", "Weight.all_keys", "Weight.size",
        "Weight.flat", "Weight.executeApi_eq", "Linked.stage_array",
        "Linked.stage_count", "Weight.Batch.via_keccak", "Weight.start_path",
        "Weight.map_path", "Weight.flatten_path", "Weight.stream",
        "Weight.leave_stream", "Weight.prefix_path", "Sponge.Keccak.returns",
        "Sponge.Keccak.execute_iff", "Sponge.Keccak.accepts_iff", "Sponge.Keccak.parsed",
        "Sponge.Keccak.Reference.round_eq",
        "Sponge.Keccak.Reference.fold_eq",
        "Sponge.Keccak.Reference.permute_eq",
        "Sponge.Keccak.Reference.block_eq",
        "Sponge.Keccak.Reference.absorb_eq",
        "Sponge.Keccak.Reference.initial_eq",
        "Sponge.Keccak.Reference.length",
        "Sponge.Keccak.Reference.bytes",
        "Sponge.Keccak.Reference.squeeze_eq",
        "Sponge.Keccak.Reference.hash_eq",
        "Sponge.Keccak.unique", "Sponge.Keccak.committed")]
    funcs.append("FormalProof4FHE.HasteBoots.ConcreteNTTGoldPlan.doubled_size_overflow")
    funcs.extend("FormalProof4FHE.HasteBoots.HayateGoldSix.Simd." + fn for fn in (
        "addition_eq", "subtraction_eq", "canon_value", "product_bound", "product_exact",
        "step_exact", "reduceTwo_value", "times_value", "reduceThree_value",
        "test_pack", "mask_lt", "test_mask", "test_or"))
    funcs.extend("FormalProof4FHE.HasteBoots.HayateGoldSix.Lazy." + fn for fn in (
        "Holds.merge", "Holds.plus", "Holds.seven", "Holds.safe", "Holds.finish",
        "convolution_eq", "convolution_bound", "lane_ok", "multiply_value", "empty_ok",
        "Represents.next", "Represents.total", "Represents.output"))
    funcs.extend("FormalProof4FHE.HasteBoots.HayateSwitch.Wire.Replay.Rust.Release." + fn
                 for fn in ("returns_iff", "submitted", "parsed", "decoded", "malformed", "decides",
                            "bad_eq", "selected_eq", "binding", "extraction",
                            "replay_iff", "replay_exists", "generated_eq", "extracted_eq",
                            "generated_binding", "generated_extraction",
                            "verified_iff",
                            "committed_bad_eq",
                            "verified_selected_eq",
                            "committed_binding",
                            "generated_committed_binding",
                            "generated_verified_extraction"))
    path = folder / "Axioms.lean"
    path.write_text("".join(f"import {module}\n" for module in modules) +
                    "".join(f"#print axioms {name}\n" for name in funcs))
    result = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, text=True,
                            stdout=subprocess.PIPE, check=True)
    for name in funcs:
        match = re.search(rf"'{re.escape(name)}' depends on axioms:\s*\[(.*?)\]",
                          result.stdout, re.S)
        if match:
            found = {s.strip() for s in match[1].split(",")}
            require(found <= {"propext", "Classical.choice", "Quot.sound"},
                    name, "unexpected axioms", sorted(found))
        else:
            require(f"'{name}' does not depend on any axioms" in result.stdout,
                    "missing axiom report", name, result.stdout)
    print(f"Checked the axiom sets of {len(funcs)} projected execution theorems.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rust", type=Path, default=ROOT.parent / "HasteBoots")
    parser.add_argument("--target-dir", type=Path, default=ROOT / "build/projected-source-target")
    parser.add_argument("--write", action="store_true",
                        help="update the generated Lean input after a reviewed source change")
    args = parser.parse_args()
    (ROOT / "build").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="projected-", dir=ROOT / "build") as folder:
        file = Path(folder) / "projected.ullbc"
        extract(args.rust.resolve(), file, args.target_dir.resolve())
        source, count, calls = render(file, args.rust.resolve())
        check_file(SOURCE, source, args.write)
        check_file(CALLS, calls, args.write)
        c = projected_crate(file)
        for name, group in HELPERS.items():
            path = SOURCE.with_name(f"HayateSwitchCode{name}.lean")
            check_file(path, render_helpers(c, group), args.write)
        extra_count = 0
        for name, (root, group, inventory_file) in EXTRA.items():
            extra = Path(folder) / (name + ".ullbc")
            extract(args.rust.resolve(), extra, args.target_dir.resolve(), root)
            c = projected_crate(extra)
            content, decls = independent(c, args.rust.resolve(), root, group,
                                         {"Weight": check_weights, "Setup": check_setup}[name])
            if name == "Setup":
                check_file(SOURCE.with_name("HayateSwitchCodeDomains.lean"),
                           render_helpers(c, DOMAINS), args.write)
                extra_count += len(DOMAINS)
            check_file(SOURCE.with_name(f"HayateSwitchCode{name}.lean"), content, args.write)
            check_file(CALLS.with_name(inventory_file), decls, args.write)
            extra_count += len(group)
        fft = Path(folder) / "fft.ullbc"
        extract(args.rust.resolve(), fft, args.target_dir.resolve(), includes=["pcs::whir"])
        with_whir = projected_crate(fft)
        fft_calls = check_fft(with_whir, projected_crate(file), args.rust.resolve())
        check_file(CALLS.with_name("projected-fft.txt"), fft_calls, args.write)
        for name, group in FFT_GROUPS.items():
            check_file(SOURCE.with_name(f"HayateSwitchCode{name}.lean"),
                       render_helpers(with_whir, group), args.write)
        algebra = Path(folder) / "algebra.ullbc"
        extract(args.rust.resolve(), algebra, args.target_dir.resolve(), includes=ALGEBRA_PATHS)
        with_algebra = projected_crate(algebra)
        algebra_calls = check_algebra(with_algebra, projected_crate(file), args.rust.resolve())
        check_file(CALLS.with_name("projected-algebra.txt"), algebra_calls, args.write)
        for name, group in ALGEBRA_GROUPS.items():
            check_file(SOURCE.with_name(f"HayateSwitchCode{name}.lean"),
                       render_helpers(with_algebra, group), args.write)
        vector = Path(folder) / "vector.ullbc"
        extract(args.rust.resolve(), vector, args.target_dir.resolve(), includes=VECTOR_PATHS)
        with_vector = projected_crate(vector)
        vector_calls = check_vectors(with_vector, with_algebra, args.rust.resolve())
        check_file(CALLS.with_name("projected-vector.txt"), vector_calls, args.write)
        for name, group in VECTOR_GROUPS.items():
            check_file(SOURCE.with_name(f"HayateSwitchCode{name}.lean"),
                       render_helpers(with_vector, group), args.write)
        hashing = Path(folder) / "hash.ullbc"
        extract(args.rust.resolve(), hashing, args.target_dir.resolve(), includes=HASH_PATHS)
        with_hash = projected_crate(hashing)
        hash_calls = check_hash(with_hash, projected_crate(file), projected_crate(Path(folder) / "Weight.ullbc"),
                                projected_crate(Path(folder) / "Setup.ullbc"), args.rust.resolve())
        check_file(CALLS.with_name("projected-hash.txt"), hash_calls, args.write)
        for name, group in HASH_GROUPS.items():
            check_file(SOURCE.with_name(f"HayateSwitchCode{name}.lean"),
                       render_helpers(with_hash, group), args.write)
        words = Path(folder) / "gold.ullbc"
        extract(args.rust.resolve(), words, args.target_dir.resolve(), includes=GOLD_PATHS)
        with_gold = projected_crate(words)
        roots = {"verify": projected_crate(file), "weights": projected_crate(Path(folder) / "Weight.ullbc"),
                 "setup": projected_crate(Path(folder) / "Setup.ullbc"), "fft": with_whir,
                 "algebra": with_algebra, "vector": with_vector}
        gold_calls = check_gold(with_gold, roots, args.rust.resolve())
        check_file(CALLS.with_name("projected-gold.txt"), gold_calls, args.write)
        for name, group in GOLD_GROUPS.items():
            check_file(SOURCE.with_name(f"HayateSwitchCode{name}.lean"),
                       render_helpers(with_gold, group), args.write)
        plans = Path(folder) / "root.ullbc"
        extract(args.rust.resolve(), plans, args.target_dir.resolve(),
                root="reduction::setup", includes=PLAN_PATHS)
        with_plans = projected_crate(plans)
        root_calls = check_root(with_plans, roots["setup"], with_gold, args.rust.resolve())
        check_file(CALLS.with_name("projected-root.txt"), root_calls, args.write)
        for name, group in ROOT_GROUPS.items():
            check_file(SOURCE.with_name(f"HayateSwitchCode{name}.lean"),
                       render_helpers(with_plans, group), args.write)
        native = Path(folder) / "native.ullbc"
        extract(args.rust.resolve(), native, args.target_dir.resolve(), includes=NATIVE_PATHS)
        with_native = projected_crate(native)
        native_calls = check_native(with_native, with_whir, with_gold, with_vector, with_plans,
                                    args.rust.resolve())
        check_file(CALLS.with_name("projected-native.txt"), native_calls, args.write)
        for name, group in NATIVE_GROUPS.items():
            check_file(SOURCE.with_name(f"HayateSwitchCode{name}.lean"),
                       render_helpers(with_native, group), args.write)
        ntt = Path(folder) / "prime.ullbc"
        extract(args.rust.resolve(), ntt, args.target_dir.resolve(), includes=PRIME_PATHS)
        with_prime = projected_crate(ntt)
        prime_calls = check_prime(with_prime, with_native, with_plans, args.rust.resolve())
        check_file(CALLS.with_name("projected-prime.txt"), prime_calls, args.write)
        for name, group in prime.GROUPS.items():
            check_file(SOURCE.with_name(f"HayateSwitchCode{name}.lean"),
                       render_helpers(with_prime, group), args.write)
        compare = Path(folder) / "compare.ullbc"
        extract(args.rust.resolve(), compare, args.target_dir.resolve(), includes=COMPARE_PATHS)
        with_compare = projected_crate(compare)
        compare_calls = check_compare(with_compare, projected_crate(file), with_gold, args.rust.resolve())
        check_file(CALLS.with_name("projected-compare.txt"), compare_calls, args.write)
        check_file(SOURCE.with_name("HayateSwitchCodeCompare.lean"),
                   render_helpers(with_compare, COMPARE), args.write)
        decoder = Path(folder) / "reader.ullbc"
        extract(args.rust.resolve(), decoder, args.target_dir.resolve(), root=READER)
        reader = projected_crate(decoder)
        reader_calls = check_reader(reader, projected_crate(file), with_gold, with_algebra, args.rust.resolve())
        check_file(CALLS.with_name("projected-reader.txt"), reader_calls, args.write)
        for name, group in READER_GROUPS.items():
            check_file(SOURCE.with_name(f"HayateSwitchCode{name}.lean"),
                       render_helpers(reader, group), args.write)
        base = Path(folder) / "commitment.ullbc"
        extract(args.rust.resolve(), base, args.target_dir.resolve(),
                root=commitment.ROOT, includes=commitment.PATHS)
        committed = projected_crate(base)
        base_calls = check_commitment(committed, roots["verify"], with_gold, with_hash, args.rust.resolve())
        check_file(CALLS.with_name("projected-commitment.txt"), base_calls, args.write)
        for name, group in commitment.GROUPS.items():
            check_file(SOURCE.with_name(f"HayateSwitchCode{name}.lean"),
                       render_helpers(committed, group), args.write)
        perm = Path(folder) / "keccak.ullbc"
        extract(args.rust.resolve(), perm, args.target_dir.resolve(),
                root=commitment.ROOT, includes=keccak.PATHS)
        keccak_image = projected_crate(perm)
        perm_calls = check_keccak(keccak_image, committed, args.rust.resolve())
        check_file(CALLS.with_name("projected-keccak.txt"), perm_calls, args.write)
        for name, group in keccak.GROUPS.items():
            check_file(SOURCE.with_name(f"HayateSwitchCode{name}.lean"),
                       render_helpers(keccak_image, group), args.write)
        tables = {**roots, "keccak": keccak_image, "commitment": committed, "gold": with_gold, "hash": with_hash,
                  "plan": with_plans, "native": with_native,
                  "compare": with_compare, "reader": reader, "prime": with_prime}
        check_file(CALLS.with_name("projected-types.txt"), type_inventory(tables), args.write)
        check_lean(Path(folder))
    helpers = sum(map(len, HELPERS.values()))
    print(f"Checked {count} normal verifier blocks, 53 direct callees, the weight accessor, "
          f"{helpers} verifier helpers, {extra_count} weight and setup bodies, "
          f"{len(FFT)} FFT bodies, {len(ALGEBRA)} algebra bodies, "
          f"{len(VECTORS)} SIMD bodies, {len(HASHES)} hash bodies, "
          f"{len(GOLD_BODIES)} Goldilocks bodies, {len(ROOT_BODIES)} plan setup bodies, "
          f"{len(NATIVE_BODIES)} native FFT bodies, {len(prime.BODIES)} prime64 and pulp bodies, "
          f"{len(COMPARE)} comparison bodies, {len(commitment.BODIES)} commitment and SHAKE bodies, "
          f"{len(keccak.BODIES)} Keccak bodies and "
          f"{len(READERS)} decoding bodies.")


if __name__ == "__main__":
    main()
