#!/usr/bin/env python3
"""Re-extract the release verifier's normal control paths and check the Lean projections."""
import argparse
import difflib
import hashlib
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from hayate_rust.concrete import EXAMPLE, extract
from hayate_rust.generate import assemble
from hayate_rust.plans import ROOTS

ROOT = Path(__file__).resolve().parents[1]
TOOLS = ROOT / "build/aeneas-release"
GENERATED = ROOT / "FormalProof4FHE/HasteBoots/HayateRustSource"

# Roots and transparent callees are explicit. All other calls are external
# to a body. In particular the branch analysis assigns no truth value to
# a protocol-specific function just because it has a familiar name.
TRANSPARENT = ("snarks", "sumcheck", "pcs", "helper")


# HayateRustRayon formalizes the indexed usize bridge, try_for_each,
# and TryReduce's shared cancellation flag for this dependency pair.
RAYON = {
    "rayon": ("1.12.0", "fb39b166781f92d482534ef4b4b1b2568f42613b53e5b6c160e24cfbfa30926d"),
    "rayon-core": ("1.13.0", "22e18b0f0062d30d4230b2e85ff77fdfe4326feb054b9783a3460d8435c8ab91"),
}


def check_rayon(rust):
    import tomllib

    lock = tomllib.loads((rust / "Cargo.lock").read_text())
    for name, (version, digest) in RAYON.items():
        packages = [p for p in lock["package"] if p["name"] == name]
        if len(packages) != 1 or packages[0]["version"] != version or packages[0].get("checksum") != digest:
            raise RuntimeError(f"review the indexed iterator proof for changed {name}")


def check_tools():
    for name, expected in runpy.run_path(str(ROOT / "scripts/extract-hasteboots-sampler"))["TOOLS"].items():
        if hashlib.sha256((TOOLS / name).read_bytes()).hexdigest() != expected:
            raise RuntimeError("unexpected extraction tool " + name)


def build(rust, folder, target):
    flags = ["--ullbc", "--monomorphize", "--sysroot", "default"]
    # Cargo also builds the vfhe library for this example. Only the example
    # contains these roots. extract() requires all four in the final crate.
    for key in ROOTS:
        flags.extend(["--start-from-if-exists", "crate::" + key])
        flags.extend(["--start-from-if-exists", "crate::prepared_" + key])
    for package in TRANSPARENT:
        flags.extend(["--include", package])
    out = folder / "release.ullbc"
    log = folder / "release.log"
    command = [TOOLS / "charon", "cargo", *flags, "--dest-file", out, "--",
               "--release", "--locked", "--offline", "-p", "vfhe", "--example", EXAMPLE]
    with log.open("w") as stream:
        subprocess.run(command, cwd=rust, check=True, stdout=stream, stderr=subprocess.STDOUT,
                       env={**os.environ, "CARGO_TARGET_DIR": str(target), "RUST_MIN_STACK": "67108864"})
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rust-root", type=Path, default=ROOT.parent / "HasteBoots")
    parser.add_argument("--target-dir", type=Path, default=ROOT / "build/hayate-source-target")
    parser.add_argument("--write", action="store_true",
                        help="replace generated modules for review after an intentional Rust change")
    args = parser.parse_args()
    check_tools()
    folder = Path(tempfile.mkdtemp(prefix="hayate-source-", dir=ROOT / "build"))
    print(f"Extraction logs in {folder}", flush=True)
    rust = args.rust_root.resolve()
    check_rayon(rust)
    modules = extract(build(rust, folder, args.target_dir.resolve()), rust)
    outputs = {}
    for name, source in assemble(modules).items():
        path = GENERATED / (name + ".lean")
        (folder / path.name).write_text(source)
        outputs[path] = source
    if args.write:
        GENERATED.mkdir(exist_ok=True)
        for path, source in outputs.items():
            path.write_text(source)
    else:
        for path, source in outputs.items():
            actual = path.read_text()
            if actual != source:
                diff = difflib.unified_diff(actual.splitlines(), source.splitlines(),
                                            fromfile=str(path), tofile=str(folder / path.name))
                print("\n".join(line[:180] for _, line in zip(range(15), diff)))
                raise RuntimeError(f"stale verifier extraction {path.name}")
    targets = ["FormalProof4FHE.HasteBoots.HayateRustSource." + p.stem for p in outputs]
    targets.extend(["FormalProof4FHE.HasteBoots.HayateRustAccepted",
                    "FormalProof4FHE.HasteBoots.HayateRustRounds",
                    "FormalProof4FHE.HasteBoots.HayateRustLayout",
                    "FormalProof4FHE.HasteBoots.HayateRustOrdinary",
                    "FormalProof4FHE.HasteBoots.HayateRustIdentity",
                    "FormalProof4FHE.HasteBoots.HayateRustFold",
                    "FormalProof4FHE.HasteBoots.HayateRustScope",
                    "FormalProof4FHE.HasteBoots.HayateRustSegments",
                    "FormalProof4FHE.HasteBoots.HayateRustOffsets",
                    "FormalProof4FHE.HasteBoots.HayateRustSchedule",
                    "FormalProof4FHE.HasteBoots.HayateRustGkr",
                    "FormalProof4FHE.HasteBoots.HayateRustVirtual",
                    "FormalProof4FHE.HasteBoots.HayateRustVerifiers",
                    "FormalProof4FHE.HasteBoots.HayateRustLaunch",
                    "FormalProof4FHE.HasteBoots.HayateRustRoleOpening",
                    "FormalProof4FHE.HasteBoots.HayateRustFilter",
                    "FormalProof4FHE.HasteBoots.HayateRustPrime",
                    "FormalProof4FHE.HasteBoots.HayateRustSeries",
                    "FormalProof4FHE.HasteBoots.HayateRustProductCalls",
                    "FormalProof4FHE.HasteBoots.HayateRustArchive",
                    "FormalProof4FHE.HasteBoots.HayateRustScript",
                    "FormalProof4FHE.HasteBoots.HayateRustAssembly",
                    "FormalProof4FHE.HasteBoots.HayateRustCertificate",
                    "FormalProof4FHE.HasteBoots.HayateRustLanes",
                    "FormalProof4FHE.HasteBoots.HayateRustFactor",
                    "FormalProof4FHE.HasteBoots.HayateRustFactorTables",
                    "FormalProof4FHE.HasteBoots.HayateRustSwitching",
                    "FormalProof4FHE.HasteBoots.HayateRustParts",
                    "FormalProof4FHE.HasteBoots.HayateRustCyclic",
                    "FormalProof4FHE.HasteBoots.HayateRustMonomial",
                    "FormalProof4FHE.HasteBoots.HayateRustDigit",
                    "FormalProof4FHE.HasteBoots.HayateRustGreater",
                    "FormalProof4FHE.HasteBoots.HayateRustPrefix",
                    "FormalProof4FHE.HasteBoots.HayateRustGateFold",
                    "FormalProof4FHE.HasteBoots.HayateRustReader",
                    "FormalProof4FHE.HasteBoots.HayateRustContext",
                    "FormalProof4FHE.HasteBoots.HayateRustDecoders",
                    "FormalProof4FHE.HasteBoots.HayateRustPairing",
                    "FormalProof4FHE.HasteBoots.HayateRustInspection",
                    "FormalProof4FHE.HasteBoots.HayateRustWrites",
                    "FormalProof4FHE.HasteBoots.HayateRustInterval",
                    "FormalProof4FHE.HasteBoots.HayateRustOrderRead",
                    "FormalProof4FHE.HasteBoots.HayateRustOuter",
                    "FormalProof4FHE.HasteBoots.HayateRustInstanceRead",
                    "FormalProof4FHE.HasteBoots.HayateRustStation",
                    "FormalProof4FHE.HasteBoots.HayateRustMaterials",
                    "FormalProof4FHE.HasteBoots.HayateRustBootstrap",
                    "FormalProof4FHE.HasteBoots.HayateRustParameters",
                    "FormalProof4FHE.HasteBoots.HayateRustEnvelope",
                    "FormalProof4FHE.HasteBoots.HayateRustBreach",
                    "FormalProof4FHE.HasteBoots.HayateRustSoundness",
                    "FormalProof4FHE.HasteBoots.HayateRustPublicRun",
                    "FormalProof4FHE.HasteBoots.HayateRustMir",
                    "FormalProof4FHE.HasteBoots.HayateRustSimulation",
                    "FormalProof4FHE.HasteBoots.HayateRustOperands",
                    "FormalProof4FHE.HasteBoots.HayateRustInterpreter",
                    "FormalProof4FHE.HasteBoots.HayateRustDataFlow",
                    "FormalProof4FHE.HasteBoots.HayateRustAvailable",
                    "FormalProof4FHE.HasteBoots.HayateRustEvaluation",
                    "FormalProof4FHE.HasteBoots.HayateRustLocals",
                    "FormalProof4FHE.HasteBoots.HayateRustLocalSteps",
                    "FormalProof4FHE.HasteBoots.HayateRustControl",
                    "FormalProof4FHE.HasteBoots.HayateRustRepresentation",
                    "FormalProof4FHE.HasteBoots.HayateRustRayon",
                    "FormalProof4FHE.HasteBoots.HayateRustInvocation",
                    "FormalProof4FHE.HasteBoots.HayateRustPrepared",
                    "FormalProof4FHE.HasteBoots.HayateRustIncreasing",
                    "FormalProof4FHE.HasteBoots.HayateRustStop",
                    "FormalProof4FHE.HasteBoots.HayateRustUnion",
                    "FormalProof4FHE.HasteBoots.HayateRustSelector",
                    "FormalProof4FHE.HasteBoots.HayateRustPanel",
                    "FormalProof4FHE.HasteBoots.HayateRustPrices",
                    "FormalProof4FHE.HasteBoots.HayateRustScreen",
                    "FormalProof4FHE.HasteBoots.HayateRustAdaptive",
                    "FormalProof4FHE.HasteBoots.HayateRustJudge",
                    "FormalProof4FHE.HasteBoots.HayateRustRecognized",
                    "FormalProof4FHE.HasteBoots.HayateRustMenu",
                    "FormalProof4FHE.HasteBoots.HayateRustFixedCalls",
                    "FormalProof4FHE.HasteBoots.HayateRustChoice",
                    "FormalProof4FHE.HasteBoots.HayateRustAlarm",
                    "FormalProof4FHE.HasteBoots.HayateRustRoutes",
                    "FormalProof4FHE.HasteBoots.HayateRustAdaptiveStop",
                    "FormalProof4FHE.HasteBoots.HayateRustHeaderTag",
                    "FormalProof4FHE.HasteBoots.HayateRustCausal",
                    "FormalProof4FHE.HasteBoots.HayateRustAssignments",
                    "FormalProof4FHE.HasteBoots.HayateRustProvenance",
                    "FormalProof4FHE.HasteBoots.HayateRustBranches",
                    "FormalProof4FHE.HasteBoots.HayateRustRegisterReads",
                    "FormalProof4FHE.HasteBoots.HayateRustRegisterBlocks",
                    "FormalProof4FHE.HasteBoots.HayateRustStores",
                    "FormalProof4FHE.HasteBoots.HayateRustDefined",
                    "FormalProof4FHE.HasteBoots.HayateRustInitialization",
                    "FormalProof4FHE.HasteBoots.HayateRustSafeReads",
                    "FormalProof4FHE.HasteBoots.HayateRustActiveRegisters",
                    "FormalProof4FHE.HasteBoots.HayateRustSnapshots",
                    "FormalProof4FHE.HasteBoots.HayateRustCells",
                    "FormalProof4FHE.HasteBoots.HayateRustFrozen",
                    "FormalProof4FHE.HasteBoots.HayateRustValueReads",
                    "FormalProof4FHE.HasteBoots.HayateRustValueBlocks",
                    "FormalProof4FHE.HasteBoots.HayateRustStack",
                    "FormalProof4FHE.HasteBoots.HayateRustReturnPlace",
                    "FormalProof4FHE.HasteBoots.HayateRustSwitches",
                    "FormalProof4FHE.HasteBoots.HayateRustControlValues",
                    "FormalProof4FHE.HasteBoots.HayateRustJumps",
                    "FormalProof4FHE.HasteBoots.HayateRustRegisterPath",
                    "FormalProof4FHE.HasteBoots.HayateRustRuntime",
                    "FormalProof4FHE.HasteBoots.HayateRustRegisterView",
                    "FormalProof4FHE.HasteBoots.HayateRustProjectTags",
                    "FormalProof4FHE.HasteBoots.HayateRustOutcomes",
                    "FormalProof4FHE.HasteBoots.HayateRustInstructions",
                    "FormalProof4FHE.HasteBoots.HayateRustMachinePath",
                    "FormalProof4FHE.HasteBoots.HayateRustExecution",
                    "FormalProof4FHE.HasteBoots.HayateRustComparators",
                    "FormalProof4FHE.HasteBoots.HayateRustModelChange",
                    "FormalProof4FHE.HasteBoots.HayateRustBoolean",
                    "FormalProof4FHE.HasteBoots.HayateRustReported",
                    "FormalProof4FHE.HasteBoots.HayateRustImports",
                    "FormalProof4FHE.HasteBoots.HayateRustSeparation",
                    "FormalProof4FHE.HasteBoots.HayateRustAtFrame",
                    "FormalProof4FHE.HasteBoots.HayateRustSource.Receivers",
                    "FormalProof4FHE.HasteBoots.HayateRustPaths",
                    "FormalProof4FHE.HasteBoots.HayateRustFrameResults",
                    "FormalProof4FHE.HasteBoots.HayateRustMarshal",
                    "FormalProof4FHE.HasteBoots.HayateRustSupply",
                    "FormalProof4FHE.HasteBoots.HayateRustLeave",
                    "FormalProof4FHE.HasteBoots.HayateRustOperate",
                    "FormalProof4FHE.HasteBoots.HayateRustEntrypoint",
                    "FormalProof4FHE.HasteBoots.HayateRustAddresses",
                    "FormalProof4FHE.HasteBoots.HayateRustOffers",
                    "FormalProof4FHE.HasteBoots.HayateRustCallLists",
                    "FormalProof4FHE.HasteBoots.HayateRustStepChoices",
                    "FormalProof4FHE.HasteBoots.HayateRustBlockChoices",
                    "FormalProof4FHE.HasteBoots.HayateRustRebuild",
                    "FormalProof4FHE.HasteBoots.HayateRustClassical",
                    "FormalProof4FHE.HasteBoots.HayateRustLoans",
                    "FormalProof4FHE.HasteBoots.HayateRustSource.Transcripts",
                    "FormalProof4FHE.HasteBoots.HayateRustSuccessors",
                    "FormalProof4FHE.HasteBoots.HayateRustOrigin",
                    "FormalProof4FHE.HasteBoots.HayateRustCreated",
                    "FormalProof4FHE.HasteBoots.HayateRustVersion",
                    "FormalProof4FHE.HasteBoots.HayateRustTransport",
                    "FormalProof4FHE.HasteBoots.HayateRustIsolation",
                    "FormalProof4FHE.HasteBoots.HayateRustReturnValues",
                    "FormalProof4FHE.HasteBoots.HayateRustPrivacy",
                    "FormalProof4FHE.HasteBoots.HayateRustForks",
                    "FormalProof4FHE.HasteBoots.HayateRustForkWalk",
                    "FormalProof4FHE.HasteBoots.HayateRustHashReceivers",
                    "FormalProof4FHE.HasteBoots.HayateRustReservedLabels",
                    "FormalProof4FHE.HasteBoots.HayateRustHashOrder",
                    "FormalProof4FHE.HasteBoots.HayateRustHeaderSites",
                    "FormalProof4FHE.HasteBoots.HayateRustDrawSites",
                    "FormalProof4FHE.HasteBoots.HayateRustWidths",
                    "FormalProof4FHE.HasteBoots.HayateRustDominance",
                    "FormalProof4FHE.HasteBoots.HayateRustUnmarked",
                    "FormalProof4FHE.HasteBoots.HayateRustLoopOrder",
                    "FormalProof4FHE.HasteBoots.HayateRustSchedules",
                    "FormalProof4FHE.HasteBoots.HayateRustExpenses",
                    "FormalProof4FHE.HasteBoots.HayateRustNormalPaths",
                    "FormalProof4FHE.HasteBoots.HayateRustReturnCheck",
                    "FormalProof4FHE.HasteBoots.HayateRustReturnAgreement",
                    "FormalProof4FHE.HasteBoots.HayateRustReturnedObjects",
                    "FormalProof4FHE.HasteBoots.HayateRustReturnCoverage",
                    "FormalProof4FHE.HasteBoots.HayateRustWhirProfile",
                    "FormalProof4FHE.HasteBoots.HayateRustWeightSites",
                    "FormalProof4FHE.HasteBoots.HayateRustTagReads",
                    "FormalProof4FHE.HasteBoots.HayateRustTagOrigins",
                    "FormalProof4FHE.HasteBoots.HayateRustTagSafety",
                    "FormalProof4FHE.HasteBoots.HayateRustWorkerSites",
                    "FormalProof4FHE.HasteBoots.HayateRustJobIndex",
                    "FormalProof4FHE.HasteBoots.HayateRustExternalSites",
                    "FormalProof4FHE.HasteBoots.HayateRustLibraryCalls",
                    "FormalProof4FHE.HasteBoots.HayateRustSupportGraph",
                    "FormalProof4FHE.HasteBoots.HayateRustSupportSites",
                    "FormalProof4FHE.HasteBoots.HayateRustSupportCoverage",
                    "FormalProof4FHE.HasteBoots.HayateRustSupportDispatch",
                    "FormalProof4FHE.HasteBoots.HayateRustExternalBodies",
                    "FormalProof4FHE.HasteBoots.HayateRustCleanup",
                    "FormalProof4FHE.HasteBoots.HayateRustAssertSites",
                    "FormalProof4FHE.HasteBoots.HayateRustWordSites",
                    "FormalProof4FHE.HasteBoots.HayateRustWordEval",
                    "FormalProof4FHE.HasteBoots.HayateRustWordFlow",
                    "FormalProof4FHE.HasteBoots.HayateRustWordOrigins",
                    "FormalProof4FHE.HasteBoots.HayateRustGuardedSites",
                    "FormalProof4FHE.HasteBoots.HayateRustGuardedSteps",
                    "FormalProof4FHE.HasteBoots.HayateRustLiveWords",
                    "FormalProof4FHE.HasteBoots.HayateRustWordAgreement",
                    "FormalProof4FHE.HasteBoots.HayateRustWordInventory",
                    "FormalProof4FHE.HasteBoots.HayateRustWordPositions",
                    "FormalProof4FHE.HasteBoots.HayateRustBlockNumbers",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcAlignment",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcConditions",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcOperations",
                    "FormalProof4FHE.HasteBoots.HayateRustBlockDepth",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcInventory",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcEval",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcTypes",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcExamples",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcEffects",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcExit",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcLiveSlots",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcOperands",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcCapture",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcCallExamples",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcExecute",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcPublic",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcDispatch",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcResume",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcReborrow",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcForward",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcGate",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcLength",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcGateState",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcLoaded",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcDelegation",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcMethod",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcEntry",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcPacking",
                    "FormalProof4FHE.HasteBoots.HayateRustLibraryScope",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcArguments",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcLink",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcWriter",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcStatic",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcStaticUse",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcReadOnly",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcImmutable",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcGlobalTrace",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcDriver",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcReceipt",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcReplay",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcPassive",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcOrdinary",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcPublicCall",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcReturnExamples",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcRawImage",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcSubmit",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcSnapshots",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcBranchReads",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcInteractions",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcEvent",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcTargets",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcCallSites",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcCallees",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcRelocate",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcEscape",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcMirror",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcRebaseStore",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcRebaseEffects",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcWriteback",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcWriteIdentity",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcSubplace",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcSiblings",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcSynchronize",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcReturnHeap",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcStack",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcStackReturn",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcCallPosition",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcCallPrefix",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcPrivateSites",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcPrivateEvent",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcPrivateImage",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerTargets",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerLink",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerPosition",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcPrivateKinds",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcPrivatePoll",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcResult",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcResultSites",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcResultLaws",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcResultCall",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcGuards",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcGuardBlocks",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcSeparate",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcGuardCheck",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcGuardMoves",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcGuardTail",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcGuardCalls",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcGuardBack",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcGuardRun",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcGuardLocal",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcGuardCompare",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcGuardEvent",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcLocalReceipt",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcLocalLibrary",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcCallFamilies",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcPending",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcReport",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerInputs",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerSites",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerAdapters",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcClosure",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcParallel",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerLibrary",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerReturn",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerEvent",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerExamples",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcTableInput",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcTableRange",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcTableClosure",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcTableSize",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcTableExecution",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcTableJobs",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcDigestSites",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcDigestCalls",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcDigestReceiver",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcTableState",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcTableBank",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcTableReady",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcTableArguments",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcTableRoots",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcTableBorrows",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcTableEnvironment",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcTableFrames",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcCallbackFrame",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcCallbackOperands",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcCallbackChild",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcTableGroups",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcUnitSites",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcCallbackBank",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcGroupSlice",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcGroupBound",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcUnitFrames",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcVectorSites",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcVectors",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcSlicePatch",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcSliceSync",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcVectorWrites",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcPathResult",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcHashSites",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcHashState",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcHashCall",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcTableServices",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcDigestReturns",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcSlotEffects",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcReadOnlyCalls",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcLeafSlots",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcLeafBorrow",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcLeafReturns",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcLeafCount",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcLeafCounter",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcLeafLength",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcLeafQueries",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcGroupLayout",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcGroupFields",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcGroupFirst",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcGroupSelect",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcGroupMembers",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcGroupLeafArgs",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcGroupHashed",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcGroupUnwrap",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcGroupDigests",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcGroupPathBound",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcGroupPathArgs",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcGroupVote",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcGroupRoute",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcGroupExecution",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcTableWorkers",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcTableVerified",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcGroupSites",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcGroupCounts",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcGroupTests",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcSliceServices",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleEntry",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleDepth",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleEmpty",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleLengths",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleCursor",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleTests",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleBreaks",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleBounds",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleRead",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleCompare",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleIteration",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleOrdered",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleQueries",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcLeafLayout",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcLeafStart",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcLeafCounts",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcLeafBuffers",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcLeafPosition",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcLeafJoinArgs",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcLeafJoin",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcLeafPick",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcLeafRow",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcLeafHashArgs",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcLeafHashed",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcLeafPush",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcLeafRoute",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcLeafFinish",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcLeafIteration",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcLeafScan",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcLeafExecution",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcLeafWords",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcLeafSites",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcLeafTests",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcForwardSites",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcForwardTransfer",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcForwardFrames",
                    "FormalProof4FHE.HasteBoots.HayateRustUllbcForwardControl"])
    subprocess.run([ROOT / "scripts/in-container", "lake", "build", *targets], cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
