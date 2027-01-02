#!/usr/bin/env python3
"""Check extracted HayateBoots kernel proofs using the pinned Charon/Aeneas release."""

import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tarfile
import tempfile

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
PROOFS = ROOT / "interop/aeneas/hayate-source"
TOOLS = ROOT / "build/aeneas-release"
PINNED = runpy.run_path(str(ROOT / "scripts/extract-hasteboots-sampler"))
RUNTIME = [
    "Aeneas.Std.Scalar.CheckedOps.Mul", "Aeneas.Std.Scalar.CheckedOps.Add",
    "Aeneas.Std.Scalar.Notations", "Aeneas.Std.Scalar.Ops.Add",
    "Aeneas.Std.Scalar.Ops.Sub", "Aeneas.Std.Scalar.Ops.Mul",
    "Aeneas.Std.Scalar.Casts", "Aeneas.Std.Slice", "Aeneas.Std.Core.Cmp",
    "Aeneas.Tactic.RustAttributes", "Aeneas.Std.Vec", "Aeneas.Std.Core.Convert",
    "Aeneas.Data.Discriminant", "Aeneas.Std.Scalar.OverflowingOps.Add",
    "Aeneas.Std.Array.ArraySlice", "Aeneas.Std.Scalar.CoreConvertNum", "Aeneas.Std.Core.Default",
    "Aeneas.Std.Array.Array", "Aeneas.Std.StringDef",
    "Aeneas.Std.Scalar.Pow", "Aeneas.Std.Core.Iter",
    "Aeneas.Std.SliceIter", "Aeneas.Std.VecIter", "Aeneas.Std.Core.Marker",
    "Aeneas.Std.Scalar.OverflowingOps.Sub",
    "Aeneas.Std.Scalar.WrappingOps.Sub",
    "Aeneas.Std.Scalar.WrappingOps.Mul",
    "Aeneas.Std.Scalar.WrappingOps.Shr",
    "Aeneas.Std.Scalar.WrappingOps.Shl",
    "Aeneas.Std.Scalar.LeadingZeros", "Aeneas.Std.Scalar.Ops.Rem",
    "Aeneas.Std.Scalar.WrappingOps.Add", "Aeneas.Std.Scalar.Bitwise", "Aeneas.Std.Scalar.Ops.Div",
]
PROJECT = ["FormalProof4FHE.HasteBoots." + name for name in
           ("HayateJointOrder", "HayateWireSelectors", "HayateRustAccepted", "HayateRustReplay",
            "HayateRustWhir", "HayateRustSix", "HayateRustRounds", "HayateRustFold", "HayateRustBatch",
            "HayateRustScope",
            "HayateRustSegments",
            "HayateProfileHeader",
            "HayateRustTokens",
            "WhirMultiProof",
            "HayateCosets",
            "WhirRankedQueries",
            "HayateRustLayout",
            "HayateRustOrdinary",
            "HayateRustIdentity",
            "HayateRustGroups", "HayateJointEngineResolveExecuted",
            "HayateJointSurfaceFreshGkrAliasReturn",
            "HayateTables",
            "HayateRustSource.Hashing",
            "HayateInitial",
            "HayateReadRows",
            "WhirSlotFlatten",
            "HayateRustWeights",
            "HayateRustAccess",
            "HayateRustProof",
            "HayateRustSupport",
            "HayateRustMatrix",
            "NativeGoldSimd",
            "HayateRustBatchPath",
            "HayateRustSparse",
            "HayateRustDeferred",
            "HayateRustAdmission",
            "HayateStageLimits",
            "HayateGeometryLayout",
            "HayateRustSchedule",
            "HayateRustFrames",
            "HayateRustOffsets",
            "HayateRustOpeningBytes",
            "HayateRustRequests",
            "HayateRustPairs",
            "HayateGrand",
            "HayateGkrMessages",
            "HayateRustTree",
            "HayateRustTreeBytes",
            "HayateTable",
            "HayateLookupEntries",
            "HayateRustGkr",
            "HayateTerminalLeaf",
            "HayateScalarQuery",
            "HayateRustVirtual",
            "HayateHashInputs",
            "HayateDigestLog",
            "HayateRustVerifiers",
            "HayateRustLaunch",
            "HayateRustRoleOpening",
            "HayateRustClosed",
            "HayateRustFilter",
            "NativeGoldPackedChallengeMeaning",
            "NativeGoldBaseInterpolation",
            "HayatePackedMessages",
            "HayateRustPrime",
            "HayateRustSeries",
            "HayateRustProductCalls",
            "HayateRustArchive",
            "HayateRustScript",
            "HayateRustAssembly",
            "HayateRustCertificate",
            "HayateRustLanes",
            "HayateRustFactor",
            "HayateRustFactorTables",
            "HayateRustSwitching",
            "HayateRustParts",
            "HayateRustCyclic",
            "HayateRustMonomial",
            "HayateRustDigit",
            "HayateRustGreater",
            "HayateRustPrefix",
            "HayateRustGateFold",
            "HayateRustReader",
            "HayateRustContext",
            "HayateRustDecoders",
            "HayateRustPairing",
            "HayateRustInspection",
            "HayateRustWrites",
            "HayateRustInterval",
            "HayateRustOrderRead",
            "HayateRustOuter",
            "HayateRustInstanceRead",
            "HayateRustStation",
            "HayateRustMaterials",
            "HayateRustBootstrap",
            "HayateRustParameters",
            "HayateRustEnvelope",
            "HayateRustBreach",
            "HayateRustSoundness",
            "HayateRustPublicRun",
            "HayateKeyEvaluation",
            "HayateStoredKey",
            "HayateRustMir",
            "HayateRustSimulation",
            "HayateRustOperands",
            "HayateRustInterpreter",
            "HayateRustDataFlow",
            "HayateRustAvailable",
            "HayateRustEvaluation",
            "HayateRustLocals",
            "HayateRustLocalSteps",
            "HayateRustControl",
            "HayateRustRepresentation",
            "HayateRustSource.Proofs",
            "HayateRustRayon",
            "HayateRustInvocation",
            "HayateRustPrepared",
            "HayateRustIncreasing",
            "HayateRustStop",
            "HayateRustUnion",
            "HayateRustSelector",
            "HayateRustPanel",
            "HayateRustPrices",
            "HayateRustScreen",
            "HayateRustAdaptive",
            "HayateRustJudge",
            "HayateRustRecognized",
            "HayateRustMenu",
            "HayateRustFixedCalls",
            "HayateRustChoice",
            "HayateRustAlarm",
            "HayateRustRoutes",
            "HayateRustAdaptiveStop",
            "HayateRustHeaderTag",
            "HayateRustCausal",
            "HayateRustSource.Messages",
            "HayateRustAssignments",
            "HayateRustProvenance",
            "HayateRustBranches",
            "HayateRustRegisterReads",
            "HayateRustRegisterBlocks",
            "HayateRustStores",
            "HayateRustDefined",
            "HayateRustInitialization",
            "HayateRustSafeReads",
            "HayateRustActiveRegisters",
            "HayateRustSnapshots",
            "HayateRustCells",
            "HayateRustFrozen",
            "HayateRustValueReads",
            "HayateRustValueBlocks",
            "HayateRustStack",
            "HayateRustReturnPlace",
            "HayateRustSwitches",
            "HayateRustControlValues",
            "HayateRustJumps",
            "HayateRustRegisterPath",
            "HayateRustRuntime",
            "HayateRustRegisterView",
            "HayateRustProjectTags",
            "HayateRustOutcomes",
            "HayateRustInstructions",
            "HayateRustMachinePath",
            "HayateRustExecution",
            "HayateRustComparators",
            "HayateRustModelChange",
            "HayateRustBoolean",
            "HayateRustReported",
            "HayateRustImports",
            "HayateRustSeparation",
            "HayateRustSource.Literals",
            "HayateRustAtFrame",
            "HayateRustSource.Receivers",
            "HayateRustPaths",
            "HayateRustFrameResults",
            "HayateRustMarshal",
            "HayateRustSupply",
            "HayateRustLeave",
            "HayateRustOperate",
            "HayateRustEntrypoint",
            "HayateRustAddresses",
            "HayateRustOffers",
            "HayateRustCallLists",
            "HayateRustStepChoices",
            "HayateRustBlockChoices",
            "HayateRustRebuild",
            "HayateRustClassical",
            "HayateRustLoans",
            "HayateRustSource.Transcripts",
            "HayateRustSuccessors",
            "HayateRustOrigin",
            "HayateRustCreated",
            "HayateRustVersion",
            "HayateRustTransport",
            "HayateRustIsolation",
            "HayateRustReturnValues",
            "HayateRustPrivacy",
            "HayateRustForks",
            "HayateRustForkWalk",
            "HayateRustHashReceivers",
            "HayateRustReservedLabels",
            "HayateRustHashOrder",
            "HayateRustHeaderSites",
            "HayateRustDrawSites",
            "HayateRustWidths",
            "HayateRustDominance",
            "HayateRustUnmarked",
            "HayateRustLoopOrder",
            "HayateRustSchedules",
            "HayateRustExpenses",
            "HayateRustNormalPaths",
            "HayateRustReturnCheck",
            "HayateRustReturnAgreement",
            "HayateRustReturnedObjects",
            "HayateRustReturnCoverage",
            "HayateRustWhirProfile",
            "HayateRustWeightSites",
            "WhirPlanRange",
            "HayateRustTagReads",
            "HayateRustTagOrigins",
            "HayateRustTagSafety",
            "HayateRustWorkerSites",
            "HayateRustJobIndex",
            "HayateRustExternalSites",
            "HayateRustLibraryCalls",
            "HayateRustSupportGraph",
            "HayateRustSupportSites",
            "HayateRustSupportCoverage",
            "HayateRustSupportDispatch",
            "HayateRustExternalBodies",
            "HayateRustCleanup",
            "HayateRustAssertSites",
            "HayateRustWordSites",
            "HayateRustWordEval",
            "HayateRustWordFlow",
            "HayateRustWordOrigins",
            "HayateRustGuardedSites",
            "HayateRustGuardedSteps",
            "HayateRustLiveWords",
            "HayateRustWordAgreement",
            "HayateRustWordInventory",
            "HayateRustWordPositions",
            "HayateRustBlockNumbers",
            "HayateRustUllbcAlignment",
            "HayateRustUllbcConditions",
            "HayateRustUllbcOperations",
            "HayateRustBlockDepth",
            "HayateRustUllbcInventory",
            "HayateRustUllbcEval",
            "HayateRustUllbcTypes",
            "HayateRustUllbcExamples",
            "HayateRustUllbcEffects",
            "HayateRustUllbcExit",
            "HayateRustUllbcLiveSlots",
            "HayateRustUllbcOperands",
            "HayateRustUllbcCapture",
            "HayateRustUllbcCallExamples",
            "HayateRustUllbcExecute",
            "HayateRustUllbcPublic",
            "HayateRustUllbcDispatch",
            "HayateRustUllbcResume",
            "HayateRustUllbcReborrow",
            "HayateRustUllbcForward",
            "HayateRustUllbcGate",
            "HayateRustUllbcLength",
            "HayateRustUllbcGateState",
            "HayateRustUllbcLoaded",
            "HayateRustUllbcDelegation",
            "HayateRustUllbcMethod",
            "HayateRustUllbcEntry",
            "HayateRustUllbcPacking",
            "HayateRustLibraryScope",
            "HayateRustUllbcArguments",
            "HayateRustUllbcLink",
            "HayateRustUllbcWriter",
            "HayateRustSource.ProofMemory",
            "HayateRustUllbcStatic",
            "HayateRustUllbcStaticUse",
            "HayateRustUllbcReadOnly",
            "HayateRustUllbcImmutable",
            "HayateRustUllbcGlobalTrace",
            "HayateRustUllbcDriver",
            "HayateRustUllbcReceipt",
            "HayateRustUllbcReplay",
            "HayateRustUllbcPassive",
            "HayateRustUllbcOrdinary",
            "HayateRustUllbcPublicCall",
            "HayateRustUllbcReturnExamples",
            "HayateRustUllbcRawImage",
            "HayateRustUllbcSubmit",
            "HayateRustUllbcSnapshots",
            "HayateRustUllbcBranchReads",
            "HayateRustUllbcInteractions",
            "HayateRustUllbcEvent",
            "HayateRustUllbcTargets",
            "HayateRustUllbcCallSites",
            "HayateRustUllbcCallees",
            "HayateRustUllbcRelocate",
            "HayateRustUllbcEscape",
            "HayateRustUllbcMirror",
            "HayateRustUllbcRebaseStore",
            "HayateRustUllbcRebaseEffects",
            "HayateRustUllbcWriteback",
            "HayateRustUllbcWriteIdentity",
            "HayateRustUllbcSubplace",
            "HayateRustUllbcSiblings",
            "HayateRustUllbcSynchronize",
            "HayateRustUllbcReturnHeap",
            "HayateRustUllbcStack",
            "HayateRustUllbcStackReturn",
            "HayateRustUllbcCallPosition",
            "HayateRustUllbcCallPrefix",
            "HayateRustUllbcPrivateSites",
            "HayateRustUllbcPrivateEvent",
            "HayateRustUllbcPrivateImage",
            "HayateRustUllbcWorkerTargets",
            "HayateRustUllbcWorkerLink",
            "HayateRustUllbcWorkerPosition",
            "HayateRustUllbcPrivateKinds",
            "HayateRustUllbcPrivatePoll",
            "HayateRustUllbcResult",
            "HayateRustUllbcResultSites",
            "HayateRustUllbcResultLaws",
            "HayateRustUllbcResultCall",
            "HayateRustUllbcGuards",
            "HayateRustUllbcGuardBlocks",
            "HayateRustUllbcSeparate",
            "HayateRustUllbcGuardCheck",
            "HayateRustUllbcGuardMoves",
            "HayateRustUllbcGuardTail",
            "HayateRustUllbcGuardCalls",
            "HayateRustUllbcGuardBack",
            "HayateRustUllbcGuardRun",
            "HayateRustUllbcGuardLocal",
            "HayateRustUllbcGuardCompare",
            "HayateRustUllbcGuardEvent",
            "HayateRustUllbcLocalReceipt",
            "HayateRustUllbcLocalLibrary",
            "HayateRustUllbcCallFamilies",
            "HayateRustUllbcPending",
            "HayateRustUllbcReport",
            "HayateRustUllbcWorkerInputs",
            "HayateRustUllbcWorkerSites",
            "HayateRustUllbcWorkerAdapters",
            "HayateRustUllbcClosure",
            "HayateRustUllbcParallel",
            "HayateRustUllbcWorkerLibrary",
            "HayateRustUllbcWorkerReturn",
            "HayateRustUllbcWorkerEvent",
            "HayateRustUllbcWorkerExamples",
            "HayateRustUllbcTableInput",
            "HayateRustUllbcTableRange",
            "HayateRustUllbcTableClosure",
            "HayateRustUllbcTableSize",
            "HayateRustUllbcTableExecution",
            "HayateRustUllbcTableJobs",
            "HayateRustUllbcDigestSites",
            "HayateRustUllbcDigestCalls",
            "HayateRustUllbcDigestReceiver",
            "HayateRustUllbcTableState",
            "HayateRustUllbcTableBank",
            "HayateRustUllbcTableReady",
            "HayateRustUllbcTableArguments",
            "HayateRustUllbcTableRoots",
            "HayateRustUllbcTableBorrows",
            "HayateRustUllbcTableEnvironment",
            "HayateRustUllbcTableFrames",
            "HayateRustUllbcCallbackFrame",
            "HayateRustUllbcCallbackOperands",
            "HayateRustUllbcCallbackChild",
            "HayateRustUllbcTableGroups",
            "HayateRustUllbcUnitSites",
            "HayateRustUllbcCallbackBank",
            "HayateRustUllbcGroupSlice",
            "HayateRustUllbcGroupBound",
            "HayateRustUllbcUnitFrames",
            "HayateRustUllbcVectorSites",
            "HayateRustUllbcVectors",
            "HayateRustUllbcSlicePatch",
            "HayateRustUllbcSliceSync",
            "HayateRustUllbcVectorWrites",
            "HayateRustUllbcPathResult",
            "HayateRustUllbcHashSites",
            "HayateRustUllbcHashState",
            "HayateRustUllbcHashCall",
            "HayateRustUllbcTableServices",
            "HayateRustUllbcDigestReturns",
            "HayateRustUllbcSlotEffects",
            "HayateRustUllbcReadOnlyCalls",
            "HayateRustUllbcLeafSlots",
            "HayateRustUllbcLeafBorrow",
            "HayateRustUllbcLeafReturns",
            "HayateRustUllbcLeafCount",
            "HayateRustUllbcLeafCounter",
            "HayateRustUllbcLeafLength",
            "HayateRustUllbcLeafQueries",
            "HayateRustUllbcGroupLayout",
            "HayateRustUllbcGroupFields",
            "HayateRustUllbcGroupFirst",
            "HayateRustUllbcGroupSelect",
            "HayateRustUllbcGroupMembers",
            "HayateRustUllbcGroupLeafArgs",
            "HayateRustUllbcGroupHashed",
            "HayateRustUllbcGroupUnwrap",
            "HayateRustUllbcGroupDigests",
            "HayateRustUllbcGroupPathBound",
            "HayateRustUllbcGroupPathArgs",
            "HayateRustUllbcGroupVote",
            "HayateRustUllbcGroupRoute",
            "HayateRustUllbcGroupExecution",
            "HayateRustUllbcTableWorkers",
            "HayateRustUllbcTableVerified",
            "HayateRustUllbcGroupSites",
            "HayateRustUllbcGroupCounts",
            "HayateRustUllbcGroupTests",
            "HayateRustUllbcSliceServices",
            "HayateRustUllbcMerkleEntry",
            "HayateRustUllbcMerkleDepth",
            "HayateRustUllbcMerkleEmpty",
            "HayateRustUllbcMerkleLengths",
            "HayateRustUllbcMerkleCursor",
            "HayateRustUllbcMerkleTests",
            "HayateRustUllbcMerkleBreaks",
            "HayateRustUllbcMerkleBounds",
            "HayateRustUllbcMerkleRead",
            "HayateRustUllbcMerkleCompare",
            "HayateRustUllbcMerkleIteration",
            "HayateRustUllbcMerkleOrdered",
            "HayateRustUllbcMerkleQueries",
            "HayateRustUllbcLeafLayout",
            "HayateRustUllbcLeafStart",
            "HayateRustUllbcLeafCounts",
            "HayateRustUllbcLeafBuffers",
            "HayateRustUllbcLeafPosition",
            "HayateRustUllbcLeafJoinArgs",
            "HayateRustUllbcLeafJoin",
            "HayateRustUllbcLeafPick",
            "HayateRustUllbcLeafRow",
            "HayateRustUllbcLeafHashArgs",
            "HayateRustUllbcLeafHashed",
            "HayateRustUllbcLeafPush",
            "HayateRustUllbcLeafRoute",
            "HayateRustUllbcLeafFinish",
            "HayateRustUllbcLeafIteration",
            "HayateRustUllbcLeafScan",
            "HayateRustUllbcLeafExecution",
            "HayateRustUllbcLeafWords",
            "HayateRustUllbcLeafSites",
            "HayateRustUllbcLeafTests",
            "HayateRustUllbcForwardSites",
            "HayateRustUllbcForwardTransfer",
            "HayateRustUllbcForwardFrames",
            "HayateRustUllbcForwardControl",
            "HayateRustUllbcForwardArguments",
            "HayateRustUllbcForwardResult",
            "HayateRustUllbcForwardChoice",
            "HayateRustUllbcForwardRoute",
            "HayateRustUllbcParameterServices",
            "HayateRustUllbcParameterCalls",
            "HayateRustUllbcParameterSteps",
            "HayateRustUllbcPlainFrame",
            "HayateRustUllbcPlainSetup",
            "HayateRustUllbcPlainPrefix",
            "HayateRustUllbcPlainBorrows",
            "HayateRustUllbcPlainAbsorb",
            "HayateRustUllbcPlainDestructors",
            "HayateRustUllbcPlainVector",
            "HayateRustUllbcPlainReset",
            "HayateRustUllbcPlainExecution",
            "HayateRustUllbcMatrixFrame",
            "HayateRustUllbcMatrixInput",
            "HayateRustUllbcMatrixVector",
            "HayateRustUllbcMatrixHash",
            "HayateRustUllbcMatrixCleanup",
            "HayateRustUllbcMatrixExecution",
            "HayateRustUllbcMatrixAvailable",
            "HayateRustUllbcParameterSites",
            "HayateRustUllbcParameterControl",
            "HayateRustUllbcParameterFrame",
            "HayateRustUllbcParameterProgress",
            "HayateRustUllbcParameterTags",
            "HayateRustUllbcParameterBranches",
            "HayateRustUllbcParameterReplay",
            "HayateRustUllbcContextFrame",
            "HayateRustUllbcContextMove",
            "HayateRustUllbcContextRoute",
            "HayateRustUllbcMatrixWrapper",
            "HayateRustUllbcMatrixEvents",
            "HayateRustUllbcBindSites",
            "HayateRustUllbcBindTransfer",
            "HayateRustUllbcBindFrame",
            "HayateRustUllbcBindChoice",
            "HayateRustUllbcBindLabels",
            "HayateRustUllbcBindMoves",
            "HayateRustUllbcBindStep",
            "HayateRustUllbcBindReads",
            "HayateRustUllbcBindBypass",
            "HayateRustUllbcBindResult",
            "HayateRustUllbcBindRoute",
            "HayateRustUllbcBindPaths",
            "HayateRustUllbcRootFrame",
            "HayateRustUllbcRootLoads",
            "HayateRustUllbcRootStart",
            "HayateRustUllbcRootTest",
            "HayateRustUllbcRootSelect",
            "HayateRustUllbcRootIndex",
            "HayateRustUllbcRootWords",
            "HayateRustUllbcRootCount",
            "HayateRustUllbcRootMoves",
            "HayateRustUllbcRootChild",
            "HayateRustUllbcRootBound",
            "HayateRustUllbcRootCopy",
            "HayateRustUllbcRootCompare",
            "HayateRustUllbcRootError",
            "HayateRustUllbcRootPush",
            "HayateRustUllbcRootNext",
            "HayateRustUllbcRootRows",
            "HayateRustUllbcRootStage",
            "HayateRustUllbcRootProgress",
            "HayateRustUllbcRootExecution",
            "HayateRustUllbcRootStable",
            "HayateRustUllbcRootMetadata",
            "HayateRustUllbcRootCaptured",
            "HayateRustUllbcRootMatch",
            "HayateRustUllbcRootLive",
            "HayateRustUllbcRootFlow",
            "HayateRustUllbcRootDestination",
            "HayateRustUllbcRootGuards",
            "HayateRustUllbcRootSites",
            "HayateRustUllbcBulkServices",
            "HayateRustUllbcStackedServices",
            "HayateRustUllbcRosterServices",
            "HayateRustUllbcGeometryServices",
            "HayateRustUllbcUsedServices",
            "HayateRustUllbcKeyServices",
            "HayateRustUllbcBulkFrame",
            "HayateRustUllbcBulkLoads",
            "HayateRustUllbcBulkBuffer",
            "HayateRustUllbcBulkStart",
            "HayateRustUllbcBulkChild",
            "HayateRustUllbcBulkSingle",
            "HayateRustUllbcBulkForward",
            "HayateRustUllbcBulkSum",
            "HayateRustUllbcBulkConfig",
            "HayateRustUllbcBulkHeader",
            "HayateRustUllbcBulkReserve",
            "HayateRustUllbcBulkEnter",
            "HayateRustUllbcBulkIndirect",
            "HayateRustUllbcBulkNext",
            "HayateRustUllbcBulkBorrow",
            "HayateRustUllbcBulkView",
            "HayateRustUllbcBulkExtend",
            "HayateRustUllbcBulkIteration",
            "HayateRustUllbcBulkLoop",
            "HayateRustUllbcBulkHash",
            "HayateRustUllbcBulkFinish",
            "HayateRustUllbcBulkExecution",
            "HayateRustUllbcBulkStage",
            "HayateRustUllbcBulkControl",
            "HayateRustUllbcBulkProgress",
            "HayateRustUllbcBulkLive",
            "HayateRustUllbcBulkGuards",
            "HayateRustUllbcBulkSites",
            "HayateRustUllbcOpenFrame",
            "HayateRustUllbcOpenLoads",
            "HayateRustUllbcOpenChoice",
            "HayateRustUllbcOpenSize",
            "HayateRustUllbcOpenLengths",
            "HayateRustUllbcOpenCompare",
            "HayateRustUllbcOpenSelect",
            "HayateRustUllbcOpenLane",
            "HayateRustUllbcOpenChild",
            "HayateRustUllbcOpenLeaf",
            "HayateRustUllbcOpenPush",
            "HayateRustUllbcOpenView",
            "HayateRustUllbcOpenPath",
            "HayateRustUllbcOpenVote",
            "HayateRustUllbcOpenReject",
            "HayateRustUllbcOpenDrop",
            "HayateRustUllbcOpenSuccess",
            "HayateRustUllbcOpenStage",
            "HayateRustUllbcOpenProgress",
            "HayateRustUllbcOpenExecution",
            "HayateRustUllbcOpenLive",
            "HayateRustUllbcOpenGuards",
            "HayateRustUllbcOpenSites",
            "HayateRustUllbcStackedFrame",
            "HayateRustUllbcStackedBorrow",
            "HayateRustUllbcStackedSuccess",
            "HayateRustUllbcStackedHash",
            "HayateRustUllbcStackedPrefix",
            "HayateRustUllbcStackedDimensions",
            "HayateRustUllbcStackedFinish",
            "HayateRustUllbcStackedExecution",
            "HayateRustUllbcStackedSites",
            "HayateRustUllbcStackedGuards",
            "HayateRustUllbcSlotProtection",
            "HayateRustUllbcSlotFrame",
            "HayateRustUllbcSlotStart",
            "HayateRustUllbcSlotRange",
            "HayateRustUllbcSlotPrefix",
            "HayateRustUllbcSlotFinish",
            "HayateRustUllbcSlotCommit",
            "HayateRustUllbcSlotExecution",
            "HayateRustUllbcSlotSites",
            "HayateRustUllbcSlotGuards",
            "HayateRustUllbcRosterFrame",
            "HayateRustUllbcRosterState",
            "HayateRustUllbcRosterStart",
            "HayateRustUllbcRosterRange",
            "HayateRustUllbcRosterBorrow",
            "HayateRustUllbcRosterBranch",
            "HayateRustUllbcRosterPrepare",
            "HayateRustUllbcRosterAppend",
            "HayateRustUllbcRosterExecution",
            "HayateRustUllbcRosterSites",
            "HayateRustUllbcRosterGuards",
            "HayateRustUllbcManifestFrame",
            "HayateRustUllbcManifestReads",
            "HayateRustUllbcManifestDirect",
            "HayateRustUllbcManifestArray",
            "HayateRustUllbcManifestSuffix",
            "HayateRustUllbcManifestBorrow",
            "HayateRustUllbcManifestExecution",
            "HayateRustUllbcManifestSites",
            "HayateRustUllbcManifestGuards",
            "HayateRustUllbcUniformFrame",
            "HayateRustUllbcUniformState",
            "HayateRustUllbcUniformReads",
            "HayateRustUllbcUniformFields",
            "HayateRustUllbcUniformBorrow",
            "HayateRustUllbcUniformResults",
            "HayateRustUllbcUniformCollect",
            "HayateRustUllbcUniformIterator",
            "HayateRustUllbcUniformReject",
            "HayateRustUllbcUniformCompare",
            "HayateRustUllbcUniformExecution",
            "HayateRustUllbcUniformSites",
            "HayateRustUllbcUniformTags",
            "HayateRustUllbcUniformGuards",
            "HayateRustUllbcGeometryFrame",
            "HayateRustUllbcGeometryState",
            "HayateRustUllbcGeometryReject",
            "HayateRustUllbcGeometryFields",
            "HayateRustUllbcGeometryStart",
            "HayateRustUllbcGeometryIter",
            "HayateRustUllbcGeometrySelect",
            "HayateRustUllbcGeometryWords",
            "HayateRustUllbcGeometryCompare",
            "HayateRustUllbcGeometryBorrow",
            "HayateRustUllbcGeometryExecution",
            "HayateRustUllbcGeometrySites",
            "HayateRustUllbcGeometryTags",
            "HayateRustUllbcGeometryGuards",
            "HayateRustUllbcUsedModel",
            "HayateRustUllbcUsedProperties",
            "HayateRustUllbcUsedRoots",
            "HayateRustUllbcUsedLoads",
            "HayateRustUllbcUsedFrame",
            "HayateRustUllbcUsedState",
            "HayateRustUllbcUsedReject",
            "HayateRustUllbcUsedInit",
            "HayateRustUllbcUsedIter",
            "HayateRustUllbcUsedLength",
            "HayateRustUllbcUsedExit",
            "HayateRustUllbcUsedBounds",
            "HayateRustUllbcUsedMask",
            "HayateRustUllbcUsedBorrow",
            "HayateRustUllbcUsedFlow",
            "HayateRustUllbcUsedCompare",
            "HayateRustUllbcUsedReferences",
            "HayateRustUllbcUsedSearch",
            "HayateRustUllbcUsedPush",
            "HayateRustUllbcUsedRows",
            "HayateRustUllbcUsedAlias",
            "HayateRustUllbcUsedExecution",
            "HayateRustUllbcUsedSites",
            "HayateRustUllbcUsedTags",
            "HayateRustUllbcUsedGuards",
            "HayateRustUllbcKeyFrame",
            "HayateRustUllbcKeyState",
            "HayateRustUllbcKeyContext",
            "HayateRustUllbcKeyReject",
            "HayateRustUllbcKeyCompare",
            "HayateRustUllbcKeyColumns",
            "HayateRustUllbcKeyReceiver",
            "HayateRustUllbcKeyExecution",
            "HayateRustUllbcKeySites",
            "HayateRustUllbcKeyAdapter",
            "HayateRustUllbcKeyOuter",
            "HayateRustUllbcKeyWrapSites",
            "HayateRustUllbcKeyGuards",
            "HayateRustUllbcForwardBorrows",
            "HayateRustUllbcForwardColumns",
            "HayateRustUllbcForwardBlocks",
            "HayateRustUllbcForwardAdapters",
            "HayateRustUllbcFixedServices",
            "HayateRustUllbcFixedCalls",
            "HayateRustUllbcFixedSteps",
            "HayateRustUllbcFixedVisible",
            "HayateRustUllbcFixedDrops",
            "HayateRustUllbcFixedFrame",
            "HayateRustUllbcFixedResponses",
            "HayateRustUllbcFixedSetup",
            "HayateRustUllbcFixedStack",
            "HayateRustUllbcFixedPrefix",
            "HayateRustUllbcFixedBorrows",
            "HayateRustUllbcFixedAbsorb",
            "HayateRustUllbcFixedVector",
            "HayateRustUllbcFixedDestructors",
            "HayateRustUllbcFixedReset",
            "HayateRustUllbcFixedExecution",
            "HayateRustUllbcFixedSites",
            "HayateRustUllbcFixedControl",
            "HayateRustUllbcFixedTags",
            "HayateRustUllbcFixedBranches",
            "HayateRustUllbcFixedReplay",
            "HayateRustUllbcDigestAdapters",
            "HayateRustUllbcNodeServices",
            "HayateRustUllbcNodeSteps",
            "HayateRustUllbcNodeFields",
            "HayateRustUllbcNodeHeader",
            "HayateRustUllbcNodeAbsorb",
            "HayateRustUllbcNodeChildren",
            "HayateRustUllbcNodeResult",
            "HayateRustUllbcNodeExecution",
            "HayateRustUllbcNodeSites",
            "HayateRustUllbcNodeControl",
            "HayateRustUllbcNodeReplay",
            "HayateRustUllbcPathData",
            "HayateRustUllbcPathPlan",
            "HayateRustUllbcPathOrder",
            "HayateRustUllbcPathKeys",
            "HayateRustUllbcPathWalk",
            "HayateRustUllbcPathStart",
            "HayateRustUllbcPathScan",
            "HayateRustUllbcPathCalls",
            "HayateRustUllbcPathVectors",
            "HayateRustUllbcPathAllocate",
            "HayateRustUllbcPathLeaves",
            "HayateRustUllbcPathPush",
            "HayateRustUllbcPathFill",
            "HayateRustUllbcPathOuter",
            "HayateRustUllbcPathLevel",
            "HayateRustUllbcPathInner",
            "HayateRustUllbcPathFields",
            "HayateRustUllbcPathSelected",
            "HayateRustUllbcPathParity",
            "HayateRustUllbcPathSibling",
            "HayateRustUllbcPathJoin",
            "HayateRustUllbcPathReject",
            "HayateRustUllbcPathStopped",
            "HayateRustUllbcPathComplete",
            "HayateRustUllbcPathAdvance",
            "HayateRustUllbcPathAvailable",
            "HayateRustUllbcPathConsume",
            "HayateRustUllbcPathOrderChildren",
            "HayateRustUllbcPathLone",
            "HayateRustUllbcPathPrefix",
            "HayateRustUllbcPathAdjacent",
            "HayateRustUllbcPathAssemble",
            "HayateRustUllbcPathOperands",
            "HayateRustUllbcPathNested",
            "HayateRustUllbcPathParent",
            "HayateRustUllbcPathTraverse",
            "HayateRustUllbcPathConsumed",
            "HayateRustUllbcPathSingleton",
            "HayateRustUllbcPathZero",
            "HayateRustUllbcPathRoot",
            "HayateRustUllbcPathExecution",
            "HayateRustUllbcPathBits",
            "HayateRustUllbcPathScalar",
            "HayateRustUllbcPathChanges",
            "HayateRustUllbcPathReplies",
            "HayateRustUllbcPathInvoke",
            "HayateRustUllbcPathSites",
            "HayateRustUllbcPathPositions",
            "HayateRustUllbcPathObserved",
            "HayateRustUllbcPathReflect",
            "HayateRustUllbcPathDepart",
            "HayateRustUllbcPathLive",
            "HayateRustUllbcPathHistory")]


def run(command, log, cwd=ROOT):
    with log.open("w") as out:
        result = subprocess.run(command, cwd=cwd, stdout=out, stderr=subprocess.STDOUT)
    if result.returncode:
        print(log.read_text(errors="replace")[-2400:], file=sys.stderr)
        raise RuntimeError(f"{command[0]} failed, see {log}")


def mounted(path):
    return "/workspace/" + path.resolve().relative_to(ROOT).as_posix()


def prepare_backend(source, out):
    """Build only the imported subset of the runtime, from the pinned revision.

    Work on an archive. Existing source checkouts and the main Lake manifest
    are left untouched. Use the workspace's locked mathlib dependencies.
    """
    archive = subprocess.check_output(["git", "-C", source, "archive", "--format=tar",
                                       PINNED["PIN"], "backends/lean"])
    with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
        tar.extractall(out, filter="data")
    for patch in [PROOFS.parent / "lean435.patch", PROOFS.parent / "stdlib435.patch",
                  PROOFS / "lean436.patch"]:
        run(["patch", "-s", "--batch", "--fuzz=0", "-p1", "-i", patch],
            out / (patch.name + ".log"), out)
    lib = out / "backends/lean"
    mathlib = ROOT / ".lake/packages/mathlib"
    lake = lib / "lakefile.lean"
    code, n = re.subn(r"require mathlib from git\n[^\n]*",
                      f'require mathlib from "{mounted(mathlib)}"', lake.read_text())
    if n != 1:
        raise RuntimeError("unexpected Lake dependency layout")
    lake.write_text(code)
    shutil.copyfile(ROOT / "lean-toolchain", lib / "lean-toolchain")
    manifest = json.loads((lib / "lake-manifest.json").read_text())
    deps = json.loads((mathlib / "lake-manifest.json").read_text())
    locked = json.loads((ROOT / "lake-manifest.json").read_text())
    names = {p["name"] for p in deps["packages"]}
    entries = [dict(p, inherited=True) for p in locked["packages"] if p["name"] in names]
    if {p["name"] for p in entries} != names:
        raise RuntimeError("missing mathlib dependency")
    manifest["packages"] = [
        dict(type="path", scope="", name="mathlib", manifestFile="lake-manifest.json",
             inherited=False, dir=mounted(mathlib), copy=False, configFile="lakefile.lean"),
        *entries,
    ]
    manifest["version"] = locked["version"]
    (lib / "lake-manifest.json").write_text(json.dumps(manifest, indent=2))
    (lib / ".lake").mkdir(exist_ok=True)
    (lib / ".lake/packages").symlink_to("/workspace/.lake/packages")
    print(f"Building Aeneas runtime in {lib}", flush=True)
    run([ROOT / "scripts/in-container", "bash", "-euc",
         'cd "$1"; shift; export LEAN_NUM_THREADS=6; lake build "$@"', "_",
         mounted(lib), *RUNTIME], out / "runtime.log")
    return lib / ".lake/build/lib/lean"


def check_adapters(items):
    actual = {key: hashlib.sha256(src.encode()).hexdigest() for key, src in items.items()}
    expected = json.loads((PROOFS / "adapters.json").read_text())
    changed = [key for key in sorted(set(expected) | set(actual))
               if expected.get(key) != actual.get(key)]
    if changed:
        raise RuntimeError("review changed Rust adapters " + ", ".join(changed))


def wire_format(rust):
    """Recover the actual unsigned writers from Cargo's locked source archive."""
    import tomllib

    lock = tomllib.loads((rust / "Cargo.lock").read_text())
    cache = Path(os.environ.get("CARGO_HOME") or Path.home() / ".cargo") / "registry/cache"

    def package(name, version, digest):
        releases = [p for p in lock["package"] if p["name"] == name]
        if (len(releases) != 1 or releases[0]["version"] != version or
                releases[0].get("checksum") != digest):
            raise RuntimeError(f"review changed serialization dependency {name}")
        for path in sorted(cache.glob(f"*/{name}-{version}.crate")):
            if hashlib.sha256(path.read_bytes()).hexdigest() == digest:
                return path
        raise RuntimeError(f"missing {name}-{version} in {cache}, run cargo fetch --locked")

    archive = package("bincode", "2.0.1",
                      "36eaf5d7b090263e8150820482d5d93cd964a81e4019913c972f4edcc6edb740")
    core = package("serde_core", "1.0.229",
                   "67dca2c9c51e58a4791a4b1ed58308b39c64224d349a935ab5039aa360942a48")
    parent = runpy.run_path(str(ROOT / "scripts/check-hasteboots-parent-serde"))
    parent["check_bincode"](archive, lock)
    parent["check_serde_core"](core, lock)

    with tarfile.open(archive) as crate:
        def read(file):
            return crate.extractfile(f"bincode-2.0.1/src/{file}.rs").read().decode()

        def extract(file, pattern):
            item, = re.findall("^" + pattern, read(file), re.M | re.S)
            return item

        dst = extract("enc/write", r"pub struct SliceWriter<.*?^\}")
        init = extract("enc/write", r"impl<'storage> SliceWriter<.*?^\}")
        put = extract("enc/write", r"impl Writer for SliceWriter<.*?^\}")
        if put.count("EncodeError::UnexpectedEnd") != 1:
            raise RuntimeError("review slice encode error")
        put = put.replace("EncodeError::UnexpectedEnd", "EncodeError")
        # Specialize mem::take to a mutable byte slice. Use an inherent
        # method so the backend retains the mutable borrow restoration.
        if put.count("core::mem::take(&mut self.slice)") != 1:
            raise RuntimeError("review slice borrow")
        # The explicit dictionary has the correct nested-reference return
        # type, including a function to restore the taken slice.
        put = put.replace("impl Writer for SliceWriter", "impl SliceWriter").replace(
            "fn write(", "pub fn write<T: Take>(").replace(
            "core::mem::take(&mut self.slice)", "T::take(&mut self.slice)")
        put = """pub trait Take {
    fn take<'a>(buf: &mut &'a mut [u8]) -> &'a mut [u8];
}
""" + put
        constants = [extract("varint/mod", f"const {name}: u8 = [0-9]+;")
                     for name in ("SINGLE_BYTE_MAX", "U16_BYTE", "U32_BYTE", "U64_BYTE", "U128_BYTE")]
        encoders = [extract("varint/encode_unsigned", rf"pub fn varint_encode_{ty}<.*?^\}}")
                    for ty in ("u32", "u64", "u128", "usize")]
        vector = extract("features/impl_alloc", r"pub\(crate\) struct VecWriter \{.*?^\}")
        write = extract("features/impl_alloc", r"impl enc::write::Writer for VecWriter \{.*?^\}")
    return """pub enum Endianness { Big, Little }
pub struct EncodeError;
pub trait Writer {
    fn write(&mut self, bytes: &[u8]) -> Result<(), EncodeError>;
}
""" + "\n".join([vector, write.replace("impl enc::write::Writer", "impl Writer", 1),
                 *constants, *encoders, dst, init, put]) + "\n"


# Aeneas cannot currently reduce the static string references carried
# through these loops. Keep each message and its branch distinct.
TABLE_ERRORS = {
    "LiftCount": "unexpected LiftWHIR multi-root column count",
    "BaseCount": "unexpected shared multi-root base block count",
    "Overflow": "LiftWHIR column block size overflow",
    "LiftSize": "unexpected LiftWHIR multi-root column block size",
    "BaseSize": "unexpected shared multi-root base block size",
    "LiftPath": "invalid LiftWHIR multi-root Merkle multiproof",
    "BasePath": "invalid shared multi-root round-0 Merkle multiproof",
}


def table_errors(whir, src):
    if whir.count("pub struct Error(pub &'static str);") != 1:
        raise RuntimeError("unexpected table diagnostic type")
    for label, message in TABLE_ERRORS.items():
        literal = json.dumps(message)
        if src.count(literal) != 1:
            raise RuntimeError("unexpected table diagnostic " + label)
        src = src.replace(literal, "Error::" + label)
    src, direct = re.subn(r'Error\((Error::[A-Za-z]+)\)', r'\1', src)
    src, branch = re.subn(r'Error\((if (?:tables\.)?lifted \{\s*Error::[A-Za-z]+\s*}'
                             r' else \{\s*Error::[A-Za-z]+\s*})\)', r'\1', src)
    if (direct, branch) != (3, 2) or "Error(" in src:
        raise RuntimeError("unexpected table diagnostic construction")
    return src


def source_items(rust):
    def read(path):
        return (rust / path).read_text()

    def one(source, pattern):
        matches = re.findall(pattern, source, flags=re.MULTILINE | re.DOTALL)
        if len(matches) != 1:
            raise RuntimeError(f"expected exactly one match for {pattern}")
        return matches[0] + "\n"

    def item(source, start):
        return one(source, "^" + re.escape(start) + r".*?^\}")

    sampler = read("helper/src/transcript.rs")
    decomposition = read("snarks/src/packed_decomposition.rs")
    pbs = read("snarks/src/packed_pbs.rs")
    classical = read("snarks/src/packed_pbs/canonical/classical.rs")
    wiring = read("snarks/src/packed_pbs/canonical/classical/wiring.rs")
    public_key = read("snarks/src/packed_pbs/canonical/classical/public_key.rs")
    profile = read("pcs/src/classical_profile.rs")
    key_stage = read("snarks/src/packed_key_switch/canonical/protocol.rs")
    canonical = read("snarks/src/packed_pbs/canonical.rs")
    nand = read("snarks/src/packed_pbs/canonical/nand.rs")
    monomial = read("snarks/src/packed_monomial.rs")
    traits = read("algebra/src/reduce/ops.rs")
    reductions = read("algebra/src/modulus/goldilocks/ops.rs")
    gold = read("algebra/src/goldilocks/mod.rs")
    modulus = read("algebra/src/modulus/goldilocks/mod.rs")
    # Specialize the two small adapters in the no-hiding 64-bit profile.
    # The two error callbacks are unobservable on successful returns.
    mapper = one(canonical, r"^    pub fn from_nand\(cfg: &Config,.*?^    \}")
    if " ".join(mapper.split()) != (
        "pub fn from_nand(cfg: &Config, s: &Statement<'_, F>) -> Result<Self, Error> { "
        "nand::nand_gate( cfg.lwe, s, "
        "|| mono::nand_lut::<F>(cfg.n, cfg.lut_step).map_err(convert), "
        '|| error("public ciphertext dimensions"), ) }'
    ):
        raise RuntimeError("unexpected V17 mapper")
    if not item(monomial, "pub fn nand_lut<").startswith(
        "pub fn nand_lut<F: PrimeField>(size: usize, stride: usize) -> Result<Vec<F>, Error> {\n    if !size.is_power_of_two() || stride == 0 {\n        return Err(error(\"invalid public LUT shape\"));\n    }\n"
        "    if stride == 1 && std::mem::size_of::<F::Value>() <= std::mem::size_of::<usize>() {\n        return Ok(dense_nand_lut(size));\n    }\n"
    ):
        raise RuntimeError("unexpected dense NAND dispatch")
    digest = item(read("pcs/src/utils/hash.rs"), "impl Hash for Shake256Hash {")
    one(digest, r"""^    const SUITE_ID: &'static str = "shake256-512-v1";$""")
    field = item(gold, "impl Field for Goldilocks {")
    one(read("algebra/src/modulus/mod.rs"),
        r"^pub use goldilocks::\{[^}]*\bP as GOLDILOCKS_P\b[^}]*\};$")
    one(gold, r"^#\[derive\([^)]*\bClone, Copy\b[^)]*\)\]\npub struct Goldilocks\(u64\);$")
    # Recreate the module path for the one constant used by the comparison.
    # Only imports, attributes on the type declarations and unused traits
    # are omitted. Rust statements and expressions are copied verbatim.
    transcript = read("helper/src/classical_transcript.rs")
    # Make the SHAKE adapter a type variable. Its release interface
    # forwards update, default, clone and finalize_xof to the hash.
    # The Lean interpretation supplies an input-indexed byte oracle.
    methods = ["pub fn new(", "pub(crate) fn checkpoint(", "pub(crate) fn fork_child(",
               "pub(crate) fn finish_linked_child(", "pub fn append_bytes(",
               "pub fn challenge_bytes("]
    # Separate the small unextracted adapters from the translated Rust.
    # A changed projection, enum layout or callback boundary requires
    # re-review before the checked instantiation may be reused.
    keys = read("snarks/src/packed_key_switch.rs")
    rotations = read("snarks/src/packed_bootstrap_key.rs")
    gkr = read("snarks/src/packed_decomposition/canonical/gkr.rs")
    dispatch = read("pcs/src/matrix_weighted/whir.rs")
    whir = read("pcs/src/whir.rs")
    batch = read("pcs/src/matrix_weighted/whir/batchfold.rs")
    def method(src, prefix):
        return one(src, "^    " + re.escape(prefix) + r".*?^    \}")

    hashes = read("pcs/src/utils/hash.rs")
    binomial = read("algebra/src/extension/binomial_extension.rs")
    deferred = read("pcs/src/matrix_weighted/whir/deferred.rs")
    lookup_mult = read("snarks/src/packed_extension_lookup/canonical/mult_gkr.rs")
    whir_pcs = item(dispatch, "impl<F, E, H> CanonicalPcs<F, H> for Parameters<F, E>")
    if "fn normalize_values" in whir_pcs or "fn normalize_claim" in whir_pcs:
        raise RuntimeError("check specialization of WHIR canonical normalization")
    lookup_backend = read("pcs/src/matrix_weighted/backend.rs")
    defaults = lookup_backend[:lookup_backend.index("    /// Authenticate one caller-derived")]
    if "fn monomial(" in binomial:
        raise RuntimeError("check specialized extension monomial")
    adapters = {
        "digit-configuration": method(decomposition, "fn validate<F: PrimeField>(")
            + item(decomposition, "fn count_digits(")
            + one(modulus, r"^pub const P: u64 = [^;]+;$")
            + one(gold, r"^    const MODULUS_VALUE: Self::Value = modulus::GOLDILOCKS_P;$"),
        "setup-assembly": item(pbs, "pub struct Config {") + method(pbs, "pub fn new<F: NTTField>(")
            + item(keys, "pub struct Config {") + method(keys, "pub fn new<F: NTTField>(")
            + item(keys, "pub struct ExpectedKey<O> {") + item(rotations, "pub struct PublicKey<O> {")
            + item(pbs, "pub struct VerifierSetup<O> {") + item(classical, "pub struct VerifierSetup<O = Digest512> {")
            + one(digest, r"^    const SUITE_ID: &'static str = [^\n]+"),
        "public-setup": item(public_key, "pub struct PublicSetup")
            + item(public_key, "pub struct Prepared<") + method(public_key, "pub fn new(")
            + method(public_key, "pub fn public_setup(")
            + item(public_key, "fn shape(")
            + item(public_key, "fn hash(")
            + item(public_key, "fn digests<") + item(public_key, "pub fn preprocess_pq128_verifier(")
            + method(rotations, "pub(crate) fn pq128(")
            + method(keys, "pub(crate) fn pq128(")
            + method(dispatch, "pub fn lift_parameters(") + method(dispatch, "pub fn whir(")
            + method(gold, "fn new(value: Self::Value)") + method(gold, "fn value(self)"),
        "projection-basis": method(read("algebra/src/extension/mod.rs"), "fn monomial(")
            + method(binomial, "fn as_base_slice(") + method(binomial, "fn with_base_component(")
            + method(binomial, "fn from_base(") + method(binomial, "fn from_base_slice(")
            + item(read("algebra/src/extension/helper.rs"), "pub fn field_to_array<")
            + item(binomial, "fn copy_extension<"),
        "lookup-comparisons": item(gkr, "pub(crate) fn is_goldilocks_radix8<")
            + item(gkr, "fn comparison_requests_interior<")
            + item(gkr, "fn comparison_requests_goldilocks_1bit_pair<")
            + item(read("snarks/src/packed_decomposition/canonical/gkr/registry.rs"),
                   "pub(super) fn virtual_requests<")
            + item(decomposition, "fn characteristic<") + item(decomposition, "fn field<")
            + item(decomposition, "pub struct Config {") + method(decomposition, "pub fn new<F: PrimeField>(")
            + method(decomposition, "pub fn num_digits<") + method(decomposition, "pub fn radix(")
            + method(decomposition, "pub fn logical_len(") + method(decomposition, "pub fn repetitions(")
            + method(gold, "fn new(value: Self::Value)") + method(gold, "fn one() -> Self {")
            + method(gold, "fn zero() -> Self {")
            + one(read("snarks/src/packed_tuple_lookup.rs"),
                  r"^#\[derive\(Clone, Debug, Serialize\)\]\npub struct Config<F> \{.*?^\}"),
        "lookup-normalize": method(defaults, "fn normalize_values(")
            + method(defaults, "fn normalize_claim(")
            + method(lookup_mult, "fn normalize_values(")
            + method(lookup_mult, "fn normalize_claim(")
            + item(read("snarks/src/packed_tuple_lookup.rs"), "pub struct Config<F>")
            + item(read("snarks/src/packed_extension_lookup/deferred.rs"), "pub struct Request<F>"),
        "rotation-sizes": method(read("snarks/src/packed_accumulator.rs"),
                                 "pub fn new(polynomial_size: usize, rounds:")
            + item(canonical, "fn usize_to_field_pbs<")
            + item(gold, "impl AddAssign<Self> for Goldilocks {")
            + item(reductions, "impl AddReduceAssign<GoldilocksModulus> for u64 {"),
        "public-frontend": method(monomial, "pub fn new(polynomial_size: usize, rotations:")
            + item(monomial, "pub fn nand_lut<")
            + item(pbs, "fn public_inputs<") + item(canonical, "fn public_inputs_general<")
            + item(canonical, "fn prefix_inputs<") + method(field, "fn value(self) -> Self::Value"),
        "prefix-projection": item(read("snarks/src/packed_monomial/canonical/prefix.rs"), "fn initial_spectrum<")
            + item(read("snarks/src/packed_monomial/canonical/prefix.rs"), "pub(super) fn terminal<")
            + item(read("snarks/src/packed_monomial/canonical/prefix.rs"), "fn gate_values<")
            + item(read("snarks/src/packed_monomial/canonical/prefix.rs"), "fn group_values<")
            + item(read("snarks/src/packed_pbs/canonical/prefix_checks.rs"), "pub(super) fn final_answers<")
            + method(read("algebra/src/goldilocks/mod.rs"), "fn is_zero(&self)")
            + method(defaults, "fn normalize_values("),
        "monomial-projection": item(read("snarks/src/packed_monomial/evaluation.rs"), "fn public_root<")
            + item(read("snarks/src/packed_monomial/evaluation.rs"), "pub(super) fn public_value<")
            + method(monomial, "pub fn evaluate<") + method(monomial, "pub fn evaluate_delta<")
            + item(read("snarks/src/packed_monomial/canonical.rs"), "fn fused_terminal<")
            + method(defaults, "fn normalize_values("),
        "accumulator-projection": item(read("snarks/src/packed_accumulator.rs"), "fn cmux_public<")
            + item(read("snarks/src/packed_accumulator.rs"), "fn accepted_cmux<")
            + item(read("snarks/src/virtual_queries.rs"), "pub(crate) fn evaluate<")
            + method(defaults, "fn normalize_values("),
        "accumulator-slices": item(read("snarks/src/virtual_schedule.rs"),
                                   "pub(crate) fn accumulator_slices<"),
        "deferred-inputs": item(deferred, "pub(super) fn commitments<")
            + item(deferred, "pub(super) fn index_sets<")
            + item(deferred, "fn transforms<") + item(dispatch, "fn deferred_lift_layouts<")
            + item(dispatch, "pub struct Parameters<") + item(dispatch, "enum InnerParams<")
            + item(whir, "pub struct LiftParameters<")
            + method(dispatch, "fn lift_logical_rows("),
        "sextic-assign": method(binomial, "fn add_assign(&mut self, rhs: Self)")
            + method(binomial, "fn mul_assign(&mut self, rhs: Self)"),
        "sextic-units": (
            method(gold, "fn zero() -> Self {") + method(gold, "fn one() -> Self {")
            + method(binomial, "fn zero() -> Self {") + method(binomial, "fn one() -> Self {")
            + item(read("algebra/src/extension/helper.rs"), "pub fn field_to_array<")
        ),
        "parameter-encoding": "".join(
            one(src, r"^#\[derive\([^\n]*\bSerialize\b[^\n]*\)\]\n" +
                re.escape(start) + r".*?^\}")
            for src, start in [
                (profile, "pub enum Backend {"), (profile, "pub struct Role {"),
                (profile, "pub struct Specification {"), (profile, "pub struct ClassicalProfile {"),
                (dispatch, "enum InnerParams<F, E> {"), (dispatch, "pub struct Parameters<F, E> {"),
                (whir, "pub struct Parameters<F, E> {"), (whir, "pub struct LiftParameters<F, E> {")])
            + item(gold, "impl Serialize for Goldilocks {")
            + one(gold, r"^    const MODULUS_VALUE: Self::Value = modulus::GOLDILOCKS_P;$")
            + one(binomial, r"^    const D: usize = D;$"),
        "digest-type": one(hashes, r"^#\[derive\(Debug, Clone, Copy, PartialEq, Eq, Hash\)\]\n"
                                    r"pub struct Digest512\(pub \[u8; 64\]\);$")
            + one(digest, r"^    type Output = Digest512;$")
            + method(hashes, "fn new() -> Self"),
        "shake-output": method(digest, "fn update_hash_value(")
            + method(digest, "fn output_reset(")
            + item(hashes, "pub struct Shake256Hash {")
            + item(hashes, "impl AsRef<[u8]> for Digest512 {")
            + item(hashes, "impl Serialize for Digest512 {"),
        "field-raw": one(field, r"^    const FIXED_LE_BYTES: .*?^    \}\);"),
        "transcript-constructors": "".join(method(sampler, "pub fn " + n + "(")
            for n in ["new_classical", "new_classical_atomic_ntt", "new_classical_atomic_phases",
                      "new_classical_atomic_zerocheck", "new_classical_atomic_columns"])
            + method(sampler, "pub fn finish_classical_child<"),

        "transcript-specialization": item(sampler, "impl<F: Field> FiatShamirTranscript<F> for Transcript<F> {")
            + item(sampler, "fn classical_prime<") + item(sampler, "fn classical_extension<")
            + method(transcript, "pub fn append_message<T:")
            + method(sampler, "pub fn fork_classical_extension<")
            + method(sampler, "pub fn with_classical_extension_child<"),
        "whir-serialization": item(gold, "impl Serialize for Goldilocks {")
            + item(read("algebra/src/extension/binomial_extension.rs"),
                   "impl<F: Serialize, const D: usize> Serialize for BinomialExtensionField<F, D> {")
            + one(whir, r"^#\[derive\(Clone, Debug, Serialize, Deserialize\)\]\npub struct SumcheckPoly<E> \{[^}]*\}"),
        "sha-state": item(transcript, "struct TranscriptShake {")
            + item(transcript, "impl Default for TranscriptShake {")
            + item(transcript, "impl Update for TranscriptShake {")
            + item(transcript, "impl TranscriptShake {"),
        "field-callback": method(transcript, "fn field_build<T>("),
        "field-callers": method(transcript, "fn field_values<T>(")
            + method(transcript, "pub fn challenge_prime<")
            + method(transcript, "pub fn challenge_extension<"),
        "sextic-callback": method(binomial, "fn from_base_fn<")
            + method(gold, "fn new(value: Self::Value)")
            + one(read("algebra/src/primitive.rs"),
                  r"^macro_rules! impl_as_from \{.*?^impl_as_from!\(u128 => [^\n]+"),
        "field-basis": item(transcript, "fn extension_basis<"),
        "child-calls": method(transcript, "pub fn with_child<")
            + method(transcript, "pub(crate) fn with_owned_child<"),
        "basis-config": item(pbs, "pub struct Config {") + item(keys, "pub struct Config {")
            + item(decomposition, "pub struct Config {")
            + method(pbs, "fn decomposition<F:")
            + method(keys, "pub(crate) fn decomposition<F:")
            + method(keys, "pub fn digits<F:")
            + method(decomposition, "pub fn new<F: PrimeField>("),
        "product-shapes": item(canonical, "fn shape<") + item(keys, "fn product_shape_dimensions<")
            + item(keys, "fn extraction_shape_dimensions<") + item(monomial, "fn product_shape<"),
        "product-normalize": item(read("snarks/src/packed_relation.rs"), "fn canonical_shape<"),
        "basis-radix": item(decomposition, "fn characteristic<")
            + method(decomposition, "pub fn radix(")
            + method(decomposition, "pub fn num_digits<")
            + item(gkr, "pub(crate) fn is_goldilocks_radix8<"),
        "root-counts": item(pbs, "pub struct VerifierSetup<")
            + item(classical, "pub struct VerifierSetup<")
            + item(rotations, "pub struct PublicKey<") + item(keys, "pub struct ExpectedKey<")
            + item(read("snarks/src/packed_bootstrap_key/canonical.rs"), "pub fn public_oracles<")
            + item(read("snarks/src/packed_key_switch/canonical.rs"), "pub fn public_oracles<")
            + item(read("snarks/src/packed_oracle.rs"), "pub(crate) fn key_columns<"),
        "round-query-shape": method(whir, "pub fn total_domain_shift(")
            + method(whir, "pub fn domain_len(") + method(whir, "pub fn domain_bits(")
            + item(whir, "pub struct Parameters<"),
        "sparse-weight-dispatch": (item(batch, "fn sparse_weights<")
                                   + item(dispatch, "impl<F, T: Fn(&mut [F])> LaneTransform<F>")
                                   + item(dispatch, "fn ntt_forward_ext<")
                                   + item(dispatch, "fn ntt_coordinates<")
                                   + item(dispatch, "fn sweep_coordinates<")
                                   + item(dispatch, "fn copy_coordinate<")),
        "whir-replies": item(whir, "fn whir_replies<") + method(binomial, "fn from_base(b: F)"),
        "whir-power": method(whir, "pub fn domain_generator(")
            + method(whir, "pub fn round_vars(") + item(whir, "fn whir_square_n<"),
        "sort-queries": item(whir, "fn ranked_queries(")
            + item(whir, "fn small_draws(") + item(whir, "fn query_keys<"),
        "extension-hash": item(whir, "fn hash_ext_block<") + item(whir, "fn hash_value_fixed<"),
        "group-selection": item(dispatch, "pub enum MultiRootProof<")
            + method(dispatch, "fn deferred_witness_group(")
            + item(batch, "pub struct BatchFoldProof<") + item(batch, "pub struct PlainBatchFoldProof<")
            + item(whir, "pub struct LiftMultiRootProof<") + item(whir, "pub struct SharedMultiRootProof<"),
    }
    check_adapters(adapters)
    # Split field_build at the callback boundary. Keep the descriptor,
    # reader, counter updates and receipt statements byte-for-byte. The
    # wrappers only expose locals and the dynamic callback's arguments.
    builder = one(transcript, r"^    fn field_build<T>\(.*?^    \}")
    def chunk(start, end):
        if builder.count(start) != 1 or builder.count(end) != 1:
            raise RuntimeError(f"unexpected field_build boundary {start} / {end}")
        return builder[builder.index(start):builder.index(end, builder.index(start))]

    begin = chunk("        let mut descriptor =", "        let sampler =")
    draw = chunk("                reader.read(", '                #[cfg(feature = "transcript-audit")]\n                {\n                    attempts')
    end_field = chunk("        let mut receipt =", "        values\n")
    field_methods = (
        "    fn field_start(&mut self, label: &[u8], p: u128, count: usize)\n"
        "        -> (TranscriptShake::Reader, TranscriptShake, u128) {\n"
        + begin + "        (reader, consumed, length)\n    }\n"
        "    fn field_finish(&mut self, label: &[u8], length: u128, consumed: TranscriptShake) {\n"
        + end_field + "    }\n"
    )
    field_draw = (
        "fn field_draw<R: XofReader, H: Update>(mut reader: R, mut consumed: H, "
        "mut length: u128, bytes: &mut [u8]) -> (R, H, u128) {\n"
        + draw + "    (reader, consumed, length)\n}\n"
    )
    xof = (
        "pub trait Update { fn update(&mut self, bytes: &[u8]); }\n"
        "pub trait XofReader { fn read(&mut self, output: &mut [u8]); }\n"
        "pub trait Xof: Update + Default + Clone {\n"
        "    type Reader: XofReader;\n"
        "    fn fresh(&self) -> Self;\n"
        "    fn finalize_xof(self) -> Self::Reader;\n}\n"
        + field_draw + item(transcript, "fn frame(")
        + item(transcript, "pub struct ClassicalTranscript {").replace(
            "struct ClassicalTranscript {", "struct ClassicalTranscript<TranscriptShake> {")
        + "impl<TranscriptShake: Xof> ClassicalTranscript<TranscriptShake> {\n"
        + "".join(one(transcript, "^    " + re.escape(fn) + r".*?^    \}") for fn in methods)
        + field_methods + "}\n"
    )

    def preparation():
        def change(text, before, after):
            if text.count(before) != 1:
                raise RuntimeError("review public setup projection: " + before)
            return text.replace(before, after)

        # Project the two single-field wrappers to their stored bytes.
        # Vec::try_into preserves every word in order on success and checks
        # the exact destination length. Keep this check on the two vectors.
        support = """type Stamp = [u8;64];
type Digest512 = Stamp;
type Error = ();
pub enum Suite { Shake256 }
pub trait Operations {
    type History;
    fn is_pq128_whir(&self) -> bool;
    fn blowup(&self) -> usize;
    fn expansion(blowup: usize) -> Option<(usize,usize)>;
    fn valid_key(&self) -> bool;
    fn has_lift(&self) -> bool;
    fn provision(&self, extra: usize, constants: (u64,u64,u64))
        -> ([Stamp;8], Vec<Stamp>, Vec<Stamp>, Self::History);
}
fn digests<const N:usize>(roots:Vec<Stamp>) -> Result<Vec<Stamp>,()> {
    if roots.len() != N { return Err(()); }
    Ok(roots)
}
"""
        # Config::new checks can only reject these fixed literal inputs.
        # Extract both actual assignments of the returned configuration.
        def config(src, name):
            record = item(src, "pub struct Config {").replace("struct Config", "struct " + name)
            new = method(src, "pub fn new<F: NTTField>(")
            signature = new[:new.index(") -> Result<Self, Error> {")].replace("<F: NTTField>", "")
            assignment = one(new, r"^        let result = Self \{.*?^        \};")
            return (record + "impl " + name + " {\n" + signature + ") -> Result<Self, Error> {\n" +
                    assignment + "        Ok(result)\n    }\n}\n")

        def roots(src, name, length):
            st = item(src, "pub struct " + name + "<O> {")
            st = st.replace("Vec<Commitment<O>>", "Vec<Stamp>").replace("<O>", "")
            ctor = method(src, "pub(crate) fn pq128(")
            ctor = change(ctor, f"roots: [O; {length}]", "roots: Vec<Stamp>")
            ctor = change(ctor, "roots: roots.into_iter().map(|root| Commitment { root }).collect(),",
                          "roots,")
            return (st + "impl " + name + " {\n" + ctor + "}\n").replace(
                "context: O", "context: Stamp").replace("config: Config", "config: Switching")
        support += config(pbs, "Config") + config(keys, "Switching")
        support += roots(rotations, "PublicKey", 16) + roots(keys, "ExpectedKey", 13)
        inner = item(pbs, "pub struct VerifierSetup<O> {")
        inner = (inner.replace("VerifierSetup<O>", "Inner").replace("bk::PublicKey<O>", "PublicKey")
                 .replace("ks::ExpectedKey<O>", "ExpectedKey").replace("Commitment<O>", "Stamp"))
        outer = (item(classical, "pub struct VerifierSetup<O = Digest512> {")
                 .replace("<O = Digest512>", "").replace("&'static str", "Suite")
                 .replace("super::super::VerifierSetup<O>", "Inner"))
        public = item(public_key, "pub struct PublicSetup {").replace(
            "PublicSetup {", "PublicSetup<L> {\n    history: L,").replace(
            "VerifierSetup<Digest512>", "VerifierSetup")
        support += inner + outer + public

        shape = item(public_key, "fn shape(").replace(
            "shape(bundle: &ProfileParameters<P>", "shape<T: Operations>(bundle: &T")
        shape = re.sub(r'Err\(error\(\s*"[^"]*",?\s*\)\)', "Err(())", shape)
        shape = change(shape, "expansion(bundle.profile().specification().blowup)\n"
                       '        .ok_or_else(|| error("unsupported PQ128 blowup"))?',
                       "match T::expansion(bundle.blowup()) { Some(p) => p, None => return Err(()) }")
        support += shape

        run = item(public_key, "pub fn preprocess_pq128_verifier(")
        run = ("pub fn preprocess_pq128_verifier<T: Operations>(bundle: &T) -> "
               "Result<PublicSetup<T::History>,Error> {\n" + run[run.index("    let extra"):])
        run = change(run, "valid_key(br, ks)", "bundle.valid_key()")
        run = change(run, 'Err(error("incorrect PQ128 public key shape or radix"))', 'Err(())')
        run = run.replace("ks::Config::new", "Switching::new").replace("::<Goldilocks>", "")
        run = run.replace(".map_err(convert)?", "?")
        # Public role getters now live at the entry of the selected parameter
        # and key provisioning callbacks. Retain the guard on role zero.
        run = run[:run.index("    let pp =")] + (
            "    if !bundle.has_lift() { return Err(()); }\n" + run[run.index("    let constants"):])
        run = run.replace("Goldilocks::new", "word")
        begin = run.index("    let (parameters, main, key)")
        run = (run[:begin] + "    let (parameters, main, key, history) = "
               "bundle.provision(extra, constants);\n" + run[run.index("    let inner ="):])
        run = (run.replace("crate::packed_pbs::VerifierSetup", "Inner")
               .replace("bk::PublicKey", "PublicKey").replace("ks::ExpectedKey", "ExpectedKey")
               .replace("digests(main)", "digests::<16>(main)")
               .replace("digests(key)", "digests::<13>(key)")
               .replace("Shake256Hash::SUITE_ID", "Suite::Shake256")
               .replace("Ok(PublicSetup {", "Ok(PublicSetup {\n        history,"))
        support += "fn word(x:u64) -> u64 { x }\n" + run

        # The immutably borrowed public parameters are carried by value.
        record = (item(public_key, "pub struct Prepared<").replace("Prepared<'a>", "Prepared<T,L>")
                  .replace("&'a ProfileParameters<P>", "T").replace("setup: PublicSetup,", "setup: PublicSetup<L>,"))
        new = method(public_key, "pub fn new(")
        new = ("impl<T: Operations> Prepared<T,T::History> {\n"
               "    pub fn new(bundle: T) -> Result<Self, Error> {\n" +
               new[new.index("        let setup"):])
        new = change(new, "preprocess_pq128_verifier(bundle, br, ks)", "preprocess_pq128_verifier(&bundle)")
        return support + record + new + "}\n"

    def sponges():
        # Only the SHAKE primitive is abstract. Keep the release adapters,
        # including mem::take and the complete, fixed-size squeeze.
        xof = """pub trait Update { fn update(&mut self, bytes: &[u8]); }
pub trait XofReader { fn read(&mut self, output: &mut [u8]); }
pub trait Xof: Update + Default + Clone {
    type Reader: XofReader;
    fn finalize_xof(self) -> Self::Reader;
}
"""
        shake = item(hashes, "pub struct Shake256Hash {").replace(
            "struct Shake256Hash {", "struct Shake256Hash<Shake256> {")
        methods = (method(hashes, "fn new() -> Self") +
                   method(digest, "fn update_hash_value(") + method(digest, "fn output_reset("))
        methods = (methods.replace("Self::Output", "Digest512")
                   .replace("sha3::digest::Update::update", "Update::update"))
        sponge = ("pub struct Digest512(pub [u8; 64]);\n#[derive(Default)]\n"
                  + shake + "impl<Shake256: Xof> Shake256Hash<Shake256> {\n" + methods + "}\n")
        struct = item(transcript, "struct TranscriptShake {").replace(
            "struct TranscriptShake {", "struct TranscriptShake<Shake256> {")
        wrapper = (item(transcript, "impl Default for TranscriptShake {") +
                   item(transcript, "impl Update for TranscriptShake {") +
                   item(transcript, "impl TranscriptShake {"))
        return (xof + sponge + "#[derive(Clone)]\n" + struct +
                wrapper.replace("impl ", "impl<Shake256: Xof> ")
                       .replace("-> impl<Shake256: Xof> XofReader", "-> Shake256::Reader")
                       .replace("TranscriptShake {", "TranscriptShake<Shake256> {"))

    def group_selection():
        # Keep the variant order and the projections used by both closures.
        # The Charon proof encoders supply the remaining fields on the Lean side.
        refs = {"BatchFold": "LiftGroup<O>", "DeferredLifted": "LiftGroup<O>",
                "PlainBatchFold": "PlainGroup<O>", "DeferredPlain": "PlainGroup<O>"}
        variants = item(dispatch, "pub enum MultiRootProof<")
        def payload(m):
            return "    " + m[1] + "(" + refs.get(m[1], "()") + "),"
        cases, count = re.subn(r"^    (\w+)\([^\n]+\),$", payload, variants, flags=re.M)
        if count != 9:
            raise RuntimeError("review group selection variants")
        decl = cases.replace("MultiRootProof<F, E, O>", "MultiRootProof<O>")
        adapter = method(dispatch, "fn deferred_witness_group(")
        adapter = (adapter.replace("fn deferred_witness_group(", "pub fn deferred_witness_group<O: PartialEq>(")
                   .replace("        &self,\n", "")
                   .replace("Self::MultiRootProof", "MultiRootProof<O>")
                   .replace("whir::", "").replace("<F, E, H::Output>", "<O>"))
        fields = ""
        for name in ["LiftMultiRootProof", "SharedMultiRootProof"]:
            members = item(whir, "pub struct " + name + "<")
            fields += "pub struct " + name + "<O> {\n"
            for field in ["tree_roots", "group_indices", "group_sizes"]:
                fields += one(members, r"^    pub " + field + ": [^,\n]+,")
            fields += "}\n"
        return (fields + "pub struct LiftGroup<O> { lift_proof: LiftMultiRootProof<O> }\n"
                + "pub struct PlainGroup<O> { shared_proof: SharedMultiRootProof<O> }\n"
                + decl + adapter)

    def radices():
        # Specialize the prime constant and its infallible decimal round trip.
        # The last two modules share exactly the same decomposition type.
        shared = (item(decomposition, "pub struct Config {") +
                  item(decomposition, "fn count_digits(") + "impl Config {\n"
                  + method(decomposition, "pub fn new<F: PrimeField>(")
                  + method(decomposition, "fn validate<F: PrimeField>(")
                  + method(decomposition, "pub fn radix(")
                  + method(decomposition, "pub fn num_digits<") + "}\n" +
                  item(gkr, "pub(crate) fn is_goldilocks_radix8<"))
        shift = method(pbs, "fn decomposition<F:")
        rotation = (item(pbs, "pub struct Config {") + "impl Config {\n" +
                    shift + "}\n").replace("Config", "Rotation").replace("decomp::Rotation", "Config")
        switching = (item(keys, "pub struct Config {") + "impl Config {\n" +
                     method(keys, "pub(crate) fn decomposition<F:") +
                     method(keys, "pub fn digits<F:") + "}\n").replace(
                         "Config", "Switching").replace("packed_decomposition::Switching", "Config")
        source = shared + rotation + switching
        source = (source.replace("<F: NTTField>", "").replace("<F: PrimeField>", "")
                  .replace("::<F>", "").replace(".map_err(convert)", "")
                  .replace("characteristic()?", "18446744069414584321u128")
                  .replace('F::MODULUS_VALUE.to_string() == "18446744069414584321"', "true")
                  .replace("Error", "()"))
        source = re.sub(r'error\(\s*"[^"]+",?\s*\)', "()", source)
        source = source.replace(".ok_or_else(|| ())", ".ok_or(())")
        return source

    def comparisons():
        # Preserve the deriving attribute on the actual 64-byte newtype.
        # The release MIR checker separately checks the scalar operators,
        # operand types and trait resolutions of the 18 call sites.
        line = "pub struct Digest512(pub [u8; 64]);"
        source = read("pcs/src/utils/hash.rs")
        if source.count("#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]\n" + line) != 1:
            raise RuntimeError("review Digest512 equality")
        return "#[derive(PartialEq)]\n" + line + """
pub fn digest(left: &Digest512, right: &Digest512) -> bool {
    *left != *right
}

pub fn suite(left: &&str, right: &&str) -> bool {
    *left != *right
}
pub fn version(left: u32, right: u32) -> bool { left != right }
pub fn dimension(left: usize,right: usize) -> bool { left != right }
pub fn empty(left: usize) -> bool {left>0}
"""

    def sortable():
        # Retain both projections, branch guard, concrete shifts, full
        # enumerated keys, both inverse closures and the final scan.
        # Model only slice::sort_unstable at the standard library boundary.
        code = item(whir, "fn ranked_queries(")
        if code.count("keys.sort_unstable();") != 2:
            raise RuntimeError("review query sort sites")
        code = code.replace("fn ranked_queries(", "pub fn ranked_queries<T: Library>(")
        code = code.replace("keys.sort_unstable();", "T::compact(&mut keys);", 1)
        code = code.replace("keys.sort_unstable();", "T::full(&mut keys);", 1)
        return ("pub trait Library {\n"
                "    fn compact(keys: &mut Vec<u32>);\n"
                "    fn full(keys: &mut Vec<(usize,usize)>);\n}\n"
                + item(whir, "fn scan_queries<") + item(whir, "fn small_draws(")
                + item(whir, "fn query_keys<") + code)

    def callback_bodies():
        def change(text, before, after):
            if text.count(before) != 1:
                raise RuntimeError("review field coefficient callback: " + before)
            return text.replace(before, after)

        def body(text):
            start = text.index("|sample| {") + len("|sample| {")
            return text[start:text.index("})", start)]

        # Monomorphize as_from(u128), new and the actual two callback bodies.
        # The reusable buffer always takes the stack branch for D = 6.
        prime = body(method(transcript, "fn field_values<T>("))
        conv = method(transcript, "pub fn challenge_prime<")
        if conv.count("F::new(F::Value::as_from(v))") != 1:
            raise RuntimeError("review prime conversion")
        prime = change(prime, "convert(sample())", "new(sample() as u64)")
        ext = body(method(transcript, "pub fn challenge_extension<"))
        before = ext.index("let mut larger")
        tail = ext.index("let mut values", before)
        stack = "&mut native[..E::D]"
        if ext[before:tail].count(stack) != 1:
            raise RuntimeError("review stack branch")
        ext = ext[:before] + "let coefficients = " + stack + ";\n                " + ext[tail:]
        ext = change(change(ext, "E::D", "6usize"), "B::zero()", "0u64")
        ext = change(ext, "B::new(B::Value::as_from(sample()))", "new(sample() as u64)")
        ext = change(ext, "E::from_base_fn", "from_base_fn")
        new = change(method(gold, "fn new(value: Self::Value)"),
                     "fn new(value: Self::Value) -> Self", "fn new(value: u64) -> u64")
        new = change(new, "Self(value)", "value")
        # array::from_fn on [u64; 6] visits each index in ascending order.
        # Specialize just that library routine, retaining the real closure.
        ctor = method(binomial, "fn from_base_fn<")
        if ctor.count("value: array::from_fn(f)") != 1:
            raise RuntimeError("review indexed sextic constructor")
        return (new + "\nfn from_base_fn<F: FnMut(usize) -> u64>(mut f:F) -> [u64;6] {\n"
                "    [f(0),f(1),f(2),f(3),f(4),f(5)]\n}\n"
                "pub fn prime<F: FnMut() -> u128>(count:usize, mut sample:F) -> Vec<u64> {"
                + prime + "}\npub fn extension<F: FnMut() -> u128>(count:usize, mut sample:F)"
                " -> Vec<[u64;6]> {" + ext + "}\n")

    def basis_builder():
        # Isolate the deterministic cold computation from the concurrent
        # immutable cache and its TypeId lookup. Keep Rust's three ranges.
        helper = item(read("algebra/src/extension/helper.rs"), "pub fn field_to_array<")
        mono = method(read("algebra/src/extension/mod.rs"), "fn monomial(")
        place = method(binomial, "fn with_base_component(")
        view = method(binomial, "fn as_base_slice(")
        zero = method(binomial, "fn zero() -> Self {")
        base = method(gold, "fn value(self)")
        canonical = item(read("algebra/src/modulus/goldilocks/mod.rs"), "pub fn to_canonical_u64(")
        # Specialize the two field types and degree. The only from_fn
        # here initializes six equal zero elements.
        array = (helper.replace("<F: Field, const D: usize>", "")
                       .replace("x: F", "x: u64").replace("[F; D]", "[u64; 6]")
                       .replace("array::from_fn(|_| F::zero())", "[0u64; 6]"))
        methods = "\n".join([place.replace("value: F", "value: u64"), view.replace("[F]", "[u64]"),
                             zero.replace("F::zero()", "0"), mono.replace("Self::D", "6")
                             .replace("Base::one()", "1")])
        start = item(transcript, "fn extension_basis<")
        part = start[start.index("    let mut basis ="):start.index("    let mut entries =")]
        mul = "E::monomial(i) * E::monomial(j)"
        if part.count(mul) != 1 or part.count("product\n                    .as_base_slice()") != 1:
            raise RuntimeError("review extension basis multiplication")
        part = part.replace("E::D", "6usize").replace(mul,
            "T::times(Six::monomial(i), Six::monomial(j))")
        # This nested early error is impossible for a [u64;6] view.
        # Keep the guard on the normal-return side as an assertion.
        part = part.replace('if product.as_base_slice().len() > 6usize {\n'
                            '                return Err("invalid extension basis");\n            }',
                            "assert!(product.as_base_slice().len() <= 6usize);")
        part = part.replace("product\n                    .as_base_slice()",
                            "value(product\n                    .as_base_slice()")
        part = part.replace(".unwrap_or_else(B::zero)\n                    .value()\n                    .as_into()",
                            ".unwrap_or(0)) as u128")
        base = base.replace("fn value(self) -> Self::Value", "fn value(word: u64) -> u64").replace("self.0","word")
        return ("const P:u64 = 18446744069414584321;\n" + canonical + base + array +
                "\npub struct Six { pub value: [u64;6] }\n"
                "pub trait Product { fn times(a:Six,b:Six) -> Six; }\nimpl Six {\n"
                + methods + "\n}\n"
                "pub fn extension_basis<T: Product>() -> Result<Vec<u8>,()> {\n"
                + part + "    Ok(basis)\n}\n")

    def hooks():
        # Specialize the high-level Fiat-Shamir wrappers to the two resolved
        # dictionaries. Keep labels, counts, order and all successful branches.
        # Engine is the boundary to stream.rs, field_build and the basis cache.
        def change(body, *pairs):
            for old, new in pairs:
                if body.count(old) != 1:
                    raise RuntimeError("review typed transcript specialization: " + old)
                body = body.replace(old, new)
            return body

        e = """pub trait Engine: Sized {
    fn new(protocol: &[u8], profile: &[u8;64]) -> Self;
    fn extension_basis() -> Vec<u8>;
    fn append_bytes(&mut self, label: &[u8], message: &[u8]);
    fn challenge_bytes(&mut self, label: &[u8], bytes: &mut [u8]);
    fn field_values(&mut self, label: &[u8], p: u128, count: usize) -> Vec<u64>;
    fn field_build(&mut self, label: &[u8], p: u128, count: usize) -> Vec<[u64;6]>;
    fn fork_child(&mut self, label: &[u8], context: &[u8]) -> Self;
    fn finish_linked_child(&mut self, label: &[u8], child: &mut Self);
    fn checkpoint(&mut self) -> [u8;64];
    fn profile_id(&self) -> [u8;64];
}
"""
        # Keep the four schedule bits, optional binding and the classical
        # branch. Legacy Merlin and its PRG are unreachable in this profile.
        binding = item(sampler, "struct ParentBinding {")
        struct = item(sampler, "pub struct Transcript<F: Field> {")
        struct = struct[:struct.index("    classical: Option<(")]
        struct = change(struct, ("Transcript<F: Field>", "Transcript<C>"),
                        ("    transcript: merlin::Transcript,\n", ""),
                        ("    sampling: Sampling<F>,\n", ""))
        struct += "    classical: Option<(C, bool)>,\n}"
        impl = "impl<C: Engine> Transcript<C> {\n"
        impl += change(method(sampler, "pub fn new() -> Self"),
            ('            transcript: merlin::Transcript::new(b""),\n', ""),
            ('            sampling: Sampling::LegacyPrg128,\n', ""),
            ('            _marker: PhantomData,\n', "")) + "\n"
        for suffix in ["", "_atomic_ntt", "_atomic_phases", "_atomic_zerocheck", "_atomic_columns"]:
            name = "new_classical" + suffix
            fn = change(method(sampler, "pub fn " + name + "("),
                        ("    where\n        F: PrimeField,\n", ""))
            if not suffix:
                fn = change(fn, ("ClassicalTranscript::new", "C::new"),
                    ("F::MODULUS_VALUE.as_into()", "18446744069414584321u128"),
                    ("classical_prime::<F>", "false"))
            impl += fn + "\n"
        impl += method(sampler, "pub fn is_classical(") + "\n"
        fork = change(method(sampler, "pub fn fork_classical_extension<"),
            ("<Base: PrimeField, EF: AbstractExtensionField<Base>>", ""),
            ("Transcript<EF>", "Transcript<C>"),
            ("bytes\n            .challenge_extension::<Base, EF>(",
             "challenge_extension(&mut bytes, "),
            ("Transcript::<EF>::new()", "Transcript::<C>::new()"),
            ("classical_extension::<Base, EF>", "true"))
        finish = change(method(sampler, "pub fn finish_classical_child<"),
            ("<EF: Field>", ""), ("Transcript<EF>", "Transcript<C>"))
        impl += fork + "\n" + finish + "\n"
        # Keep both append_message bodies, including their error paths,
        # passing the concrete bincode dictionary as the Serialize trait.
        e += """pub trait Serialize {
    fn encode_to_vec(&self) -> Result<Vec<u8>, ()>;
}
"""
        encode = change(method(transcript, "pub fn append_message<"),
            ("pub fn append_message<", "pub fn encode_message<"),
            ("<T: Serialize>", "<T: Serialize, C: Engine>"),
            ("&mut self,", "t: &mut C,"), ("bincode::error::EncodeError", "()"),
            ("bincode::serde::encode_to_vec(message, bincode::config::standard())?",
             "message.encode_to_vec()?"), ("self.append_bytes", "t.append_bytes"))
        part = method(sampler, "fn append_message<")
        part = part[:part.index("\n        }") + len("\n        }")]
        part = change(part, ('bytes\n                .append_message(label, msg)\n'
                       '                .expect("serializable public message");',
                       "let Ok(()) = encode_message(bytes, label, msg) else { panic!() };"))
        impl += part + "\n        panic!()\n    }\n"
        e += encode + "\n"
        # The release getters have three fallback branches, selected only
        # when classical is None. The partial functions reject that case.
        for fn, ty, stage, expected in [
                ("get_challenge_bytes", "", "", ""),
                ("get_challenge", "[u64;6]", "classical_extension", "true"),
                ("get_vec_challenge", "Vec<u64>", "classical_prime", "false")]:
            part = method(sampler, "fn " + fn + "(")
            part = part[:part.index("\n        }") + len("\n        }")]
            if stage:
                part = change(part, (("-> Vec<F>" if expected == "false" else "-> F"), "-> " + ty),
                    ("return sample(bytes,", f"assert!(*sample == {expected});\n            return {stage}(bytes,"))
            impl += part + "\n        panic!()\n    }\n"
        impl += method(sampler, "pub fn uses_atomic_zerocheck(") + "\n}\n"
        prime = change(method(transcript, "pub fn challenge_prime<"),
            ("<F: PrimeField>(&mut self", "<C: Engine>(t: &mut C"), ("Vec<F>", "Vec<u64>"),
            ("self.append_bytes", "t.append_bytes"), ("self.field_values", "t.field_values"),
            ("F::MODULUS_VALUE.as_into()", "18446744069414584321u128"),
            (", |v| {\n            F::new(F::Value::as_from(v))\n        }", ""))
        ext = method(transcript, "pub fn challenge_extension<")
        ext = ext[:ext.index(", |sample| {")] + "))\n    }\n"
        ext = change(ext, ("<B: PrimeField, E: AbstractExtensionField<B>>", "<C: Engine>"),
            ("&mut self,", "t: &mut C,"), ("Vec<E>", "Vec<[u64;6]>"),
            ("if E::D == 0", "if 6usize == 0"),
            ("checked_mul(E::D)", "checked_mul(6)"),
            ("extension_basis::<B, E>()?", "C::extension_basis()"),
            ("B::MODULUS_VALUE.as_into()", "18446744069414584321u128"))
        ext = ext.replace("self.", "t.")
        cp = change(item(sampler, "fn classical_prime<"), ("<F: PrimeField>", "<C: Engine>"),
            ("&mut ClassicalTranscript", "&mut C"), ("Vec<F>", "Vec<u64>"),
            ("t.challenge_prime(", "challenge_prime(t, "))
        ce = change(item(sampler, "fn classical_extension<"),
            ("<Base: PrimeField, F: AbstractExtensionField<Base>>", "<C: Engine>"),
            ("&mut ClassicalTranscript", "&mut C"), ("Vec<F>", "Vec<[u64;6]>"),
            ("t.challenge_extension::<Base, F>(", "challenge_extension(t, "))
        # Erase the static lifetime on each label, retaining owned bytes
        # at the one point where a label escapes into a parent binding.
        binding = change(binding, ("&'static [u8]", "Vec<u8>"))
        impl = change(impl, ("            label,\n", "            label: label.to_vec(),\n"),
                      ("(binding.label, bytes)", "(&binding.label, bytes)"))
        code = "\n".join((e,binding,struct,impl,prime,ext,cp,ce)).replace("&'static [u8]", "&[u8]")
        # Failure reasons are not observable at normal return.
        code = re.sub(r'\.expect\("[^"]*"\)', ".unwrap()", code)
        code = re.sub(r'(Err|ok_or)\("[^"]*"\)', r"\1(())", code)
        # Borrow through pattern matching. Aeneas cannot split the mutable
        # option returned by Option::as_mut(). This is the Some/None split
        # of each individual unwrap or ok_or, including its failure branch.
        code = code.replace("&'static str", "()")
        first = "value\n            .classical\n            .as_mut()\n            .unwrap()\n            .0"
        if code.count(first) != 4:
            raise RuntimeError("review constructor borrow")
        code = code.replace(first, "let Some((bytes, _)) = &mut value.classical else { panic!() };\n        bytes")
        for local, base, n in (("parent", "self", 2), ("bytes", "child", 1)):
            borrow = f"let ({local}, _) = {base}.classical.as_mut().ok_or(())?;"
            if code.count(borrow) != n:
                raise RuntimeError("review engine borrow")
            code = code.replace(borrow, f"let Some(({local}, _)) = &mut {base}.classical else {{ return Err(()) }};")
        # Preserve both expect branches without linking Formatter.
        code = change(code,
            ('challenge_extension(&mut bytes, b"typed extension identity", 0)\n            .unwrap();',
             'let Ok(_) = challenge_extension(&mut bytes, b"typed extension identity", 0) else { panic!() };'),
            ("challenge_extension(t, label, count)\n        .unwrap()",
             "let Ok(xs) = challenge_extension(t, label, count) else { panic!() };\n    xs"))
        return change(code, ("let binding = child\n            .classical_parent\n"
            "            .as_ref()\n            .ok_or(())?;",
            "let Some(binding) = &child.classical_parent else { return Err(()) };"))

    def digest_bytes():
        # Keep the exact split and both checked conversions from Digest512.
        # End the adapter at Serde's serialization of the fixed array pair.
        return """pub mod serde {
    pub trait Serializer {
        type Ok;
        type Error;
        fn serialize_halves(self, first: &[u8; 32], last: &[u8; 32]) -> Result<Self::Ok, Self::Error>;
    }
}
pub trait Serialize {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error>;
}
impl Serialize for (&[u8; 32], &[u8; 32]) {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_halves(self.0, self.1)
    }
}
""" + one(hashes, r"^pub struct Digest512\(pub \[u8; 64\]\);$") + item(hashes, "impl Serialize for Digest512 {")

    def sextic_bytes():
        # Specialize the field representation to u64 and Serde's dictionary to
        # a recorder. Keep the length argument and every call in Rust order.
        sig = "impl<F: Serialize, const D: usize> Serialize for BinomialExtensionField<F, D> {"
        body = item(binomial, sig)
        header = """    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {"""
        if body.count(header) != 1:
            raise RuntimeError("review sextic Serialize signature")
        body = body.replace(sig, "impl<const D: usize> BinomialExtensionField<D> {")
        body = body.replace(header,
            "    pub fn serialize(&self, serializer: Recorder) -> Result<(usize, Vec<u64>), ()> {")
        return """pub struct BinomialExtensionField<const D: usize> { value: [u64; D] }
pub struct Recorder;
pub struct Sequence { length: usize, values: Vec<u64> }
impl Recorder {
    fn serialize_seq(self, length: Option<usize>) -> Result<Sequence, ()> {
        match length {
            Some(length) => Ok(Sequence { length, values: Vec::new() }),
            None => Err(()),
        }
    }
}
impl Sequence {
    fn serialize_element(&mut self, item: &u64) -> Result<(), ()> {
        self.values.push(*item);
        Ok(())
    }
    fn end(self) -> Result<(usize, Vec<u64>), ()> {
        Ok((self.length, self.values))
    }
}
""" + body

    def key_data():
        # Specialize the basis value type to Goldilocks words. Preserve the
        # NTT key, ciphertext and polynomial records and their physical order.
        basis = read("algebra/src/decompose_basis.rs")
        poly = read("algebra/src/polynomial/univariate/ntt_polynomial.rs")
        def ntt(path, name):
            src = read("lattice/src/" + path + ".rs")
            return src[src.index("pub struct " + name + "<"):]
        rlwe = ntt("rlwe", "NTTRLWE")
        gadget = ntt("gadget/rlwe", "NTTGadgetRLWE")
        rgsw = ntt("rgsw", "NTTRGSW")
        text = ("type Goldilocks = u64;\n#[derive(Clone, Copy)]\n"
                + item(basis, "pub struct Basis<").replace("<F: DecomposableField>", "")
                + "impl Basis {\n" + method(basis, "pub fn bits(") + "}\n"
                + item(poly, "pub struct NTTPolynomial<")
                + "impl<F> NTTPolynomial<F> {\n" + method(poly, "pub fn as_slice(") + "}\n"
                + item(rlwe, "pub struct NTTRLWE<")
                + "impl<F> NTTRLWE<F> {\n" + method(rlwe, "pub fn a_slice(")
                + method(rlwe, "pub fn b_slice(") + "}\n"
                + item(gadget, "pub struct NTTGadgetRLWE<")
                + "impl<F> NTTGadgetRLWE<F> {\n" + method(gadget, "pub fn data(")
                + method(gadget, "pub fn basis(") + "}\n"
                + item(rgsw, "pub struct NTTRGSW<")
                + "impl<F> NTTRGSW<F> {\n" + method(rgsw, "pub fn c_neg_s_m(")
                + method(rgsw, "pub fn c_m(") + "}\n"
                + item(public_key, "fn valid_gadget(") + item(public_key, "fn valid_key(")
                + item(public_key, "fn rotation_cell(") + item(public_key, "fn switch_cell(")
                + item(public_key, "fn pq128_gate_count("))
        # Both Vec views borrow all elements in order.
        return (text.replace("F::Value", "u64").replace("Basis<F>", "Basis")
                .replace("F: Field", "F").replace("F: NTTField", "F")
                .replace("self.data.as_ref()", "&self.data")
                .replace("self.data.as_slice()", "&self.data"))

    def inventory():
        # The WHIR schedule validator specializes the Goldilocks representation
        # and never reads the extension phantom marker.
        cfg = read("pcs/src/classical_profile/pq128.rs").split("#[cfg(test)]")[0]
        geom = read("pcs/src/matrix_weighted/whir/pq128.rs").split("#[cfg(test)]")[0]
        text = ("use std::marker::PhantomData;\n#[derive(Clone, Copy)]\n"
                + one(gold, r"^pub struct Goldilocks\(u64\);$")
                + "impl Goldilocks {\n"
                + method(gold, "fn value(self)").replace("Self::Value", "u64")
                + method(gold, "fn is_canonical(").replace("modulus::GOLDILOCKS_P", "P")
                + "}\n" + one(modulus, r"^pub const P: u64 = .*?;$")
                + item(modulus, "pub fn to_canonical_u64(")
                + "type GoldilocksExtension6 = ();\n"
                + item(profile, "pub enum Backend {") + item(profile, "pub struct Role {")
                + item(profile, "pub struct Specification {") + item(profile, "pub struct ClassicalProfile {")
                + item(profile, "pub struct ProfileParameters<P> {")
                + "mod whir { use super::*;\n"
                + item(whir, "pub struct Parameters<F, E> {").replace("    #[serde(skip)]\n", "")
                + item(whir, "pub struct LiftParameters<F, E> {")
                + "}\n"
                + item(dispatch, "pub struct Parameters<F, E> {").replace(
                    '    #[serde(skip_serializing_if = "Option::is_none")]\n', '')
                + item(dispatch, "enum InnerParams<F, E> {")
                + "mod schedule { use super::*;\n"
                + geom[geom.index("fn products("):]
                + "}\nuse schedule::matrix;\n"
                + cfg[cfg.index("#[derive(Clone, Copy)]"):])
        # Only the contents of the suite strings are observed. Instantiate
        # their lifetime with the lifetime of the enclosing parameters.
        text = text.replace("ClassicalProfile", "ClassicalProfile<'a>").replace("&'static str", "&'a str")
        text = text.replace("ProfileParameters<", "ProfileParameters<'a, ")
        text = text.replace("impl ProfileParameters", "impl<'a> ProfileParameters")
        text = text.replace("fn descriptor(", "fn descriptor<'a>(")
        return text

    def coordinates():
        header = "impl<F: Field + BinomialExtensionParameters<D>, const D: usize> "
        extension = read("algebra/src/goldilocks/extension.rs")
        # Keep the original specialized branch. For the selected degree
        # the fallback cannot be reached. In Lean, prove separately that
        # specialized_mul never returns None on a normal return.
        multiply = item(binomial, header + "Mul\n")
        end = "        let w = F::binomial_w();"
        if multiply.count(end) != 1:
            raise RuntimeError("unexpected multiplication fallback")
        head = multiply[:multiply.index(end)]
        one(binomial, r"^#\[derive\(Copy, Clone, Eq, PartialEq, PartialOrd, Ord, Hash, Debug, TransparentWrapper\)\]\n"
                      r"#\[repr\(transparent\)\]\npub struct BinomialExtensionField<")
        return (
            "use std::ops::{AddAssign,SubAssign};\n"
            + item(traits, "pub trait AddReduceAssign<") + item(traits, "pub trait SubReduceAssign<")
            + item(reductions, "impl AddReduceAssign<GoldilocksModulus> for u64 {")
            + item(reductions, "impl SubReduceAssign<GoldilocksModulus> for u64 {")
            + item(gold, "impl AddAssign<Self> for Goldilocks {")
            + item(gold, "impl SubAssign<Self> for Goldilocks {")
            + "pub trait BinomialExtensionParameters<const D: usize>: Copy + AddAssign + SubAssign + Mul<Output=Self> {\n"
              "    fn specialized_mul(a:&[Self;D],b:&[Self;D]) -> Option<[Self;D]>;\n}\n"
            + "impl BinomialExtensionParameters<6> for Goldilocks {\n"
            + method(extension, "fn specialized_mul(a: &[Self; 6]") + "}\n"
            + "#[derive(Copy, Clone, PartialEq)]\n" + item(binomial, "pub struct BinomialExtensionField<")
            + item(binomial, header + "Add\n")
            + item(binomial, header + "Sub\n")
            + item(binomial, header + "Mul<F>")
            + head + "        panic!()\n    }\n}\n"
        )

    def word_arithmetic():
        extension = read("algebra/src/goldilocks/extension.rs")
        # Lower only the reviewed x86-64 inline assembly. ADD writes
        # the wrapped sum and CF. SBB r32,r32 consumes CF and clears
        # the high half of the destination. No assembly operands alias
        # the stack or memory. See Wide.lean.in for the flag proof.
        asm = item(modulus, "unsafe fn add_no_canonicalize_trashing_input(")
        shape = re.sub(r"//[^\n]*", "", asm)
        shape = " ".join(shape.split())
        if shape != (
            "unsafe fn add_no_canonicalize_trashing_input(x: u64, y: u64) -> u64 { "
            "let res_wrapped: u64; let adjustment: u64; unsafe { core::arch::asm!( "
            '"add {0}, {1}", "sbb {1:e}, {1:e}", inlateout(reg) x => res_wrapped, '
            "inlateout(reg) y => adjustment, options(pure, nomem, nostack), ); } "
            "res_wrapped + adjustment }"
        ) or '#[cfg(target_arch = "x86_64")]\n' + asm not in modulus:
            raise RuntimeError("unexpected x86 carry program")
        lower = (
            asm[:asm.index("    let res_wrapped:")]
            + "    let (res_wrapped, carry) = x.overflowing_add(y);\n"
              "    let adjustment = 0u32.wrapping_sub(carry as u32) as u64;\n"
            + asm[asm.index("    res_wrapped + adjustment"):]
        )

        return (
            "mod reduce {\n" + item(traits, "pub trait SubReduce<") + "}\n"
            + "use reduce::SubReduce;\n"
            + item(traits, "pub trait MulReduce<")
            + item(traits, "pub trait MulReduceAssign<")
            + item(reductions, "impl SubReduce<GoldilocksModulus> for u64 {")
            + item(reductions, "impl MulReduce<GoldilocksModulus> for u64 {")
            + item(reductions, "impl MulReduceAssign<GoldilocksModulus> for u64 {")
            + "use std::ops::{Sub,Mul,MulAssign};\n"
            + item(gold, "impl MulAssign<Self> for Goldilocks {")
            + item(gold, "impl Sub<Self> for Goldilocks {")
            + item(gold, "impl Mul<Self> for Goldilocks {")
            + item(modulus, "const fn split(")
            + lower
            + item(modulus, "pub(crate) fn reduce128(")
            + item(modulus, "pub(crate) fn reduce160(")
            + item(extension, "fn add160(")
            + item(extension, "fn mul7_160(")
            + item(extension, "fn goldilocks_ext6_mul(")
        )

    tree = read("pcs/src/utils/merkle_tree.rs")
    multi = method(tree, "pub fn check_multi(")
    # Keep the body verbatim. Its sole type parameter moves out of the
    # surrounding MerkleTree impl. Extract the default node method too.
    def branches():
        return (
            "trait Hash {\n"
            "    type Output: Copy + PartialEq;\n"
            "    fn hash_internal_node(level: u8, node_idx: u32, "
            "left: &Self::Output, right: &Self::Output) -> Self::Output;\n"
            "}\n\n" + item(tree, "pub struct MerkleMultiProof<O> {") +
            multi.replace("pub fn check_multi(", "pub fn check_multi<H: Hash>(")
        )

    def public_sizes():
        acc = read("snarks/src/packed_accumulator.rs")
        sh = method(acc, "pub fn new(polynomial_size: usize, rounds:")
        sh = sh[:sh.index("        polynomial_size\n")] + sh[sh.index("        Ok(Self {"):]
        sh = re.sub(r"crate::virtual_queries::padded_rows\(rounds\)\s*\.ok_or_else\([^\n]*\?",
                    "match padded_rows(rounds) {Some(n) => n, None => return Err(())}", sh)
        basis = method(decomposition, "pub fn radix(")
        basis = basis[:basis.index("        1usize")] + "        Ok(1usize << self.basis_bits)\n    }\n"
        field_word = item(canonical, "fn usize_to_field_pbs<")
        # Goldilocks AddAssign mutates by exactly the same add_reduce.
        field_word = field_word.replace("out += base;", "out = out + base;")
        field_word = re.sub(r"\bF\b", "Goldilocks", field_word.replace("<F: Field>", ""))
        body = (item(acc, "pub struct Shape {") + "impl Shape {\n" + sh + "}\n"
                + item(decomposition, "pub struct Config {").replace("Config", "BaseConfig")
                + "impl BaseConfig {\n" + basis + "}\n"
                + "impl Goldilocks {\n" + method(gold, "fn one() -> Self {") + "}\n" + field_word)
        return re.sub(r'error\("[^"]+"\)', "()", re.sub(r"\bError\b", "()", body))

    def public_frontend():
        # Specialize integer casts and Field::value to Goldilocks on a
        # 64-bit target. Keep the rounding, plan and LUT loops in Rust.
        rounding = read("algebra/src/modulus_switching.rs")
        primitive = read("algebra/src/primitive.rs")
        if not (re.search(r"impl_as_from!\(u64 => \{[^}]*\bu128\b", primitive) and
                "fn as_from(value: $T) -> $U { value as $U }" in primitive and
                "T::as_from(self)" in primitive):
            raise RuntimeError("review u64 to u128 conversion")
        digits = method(monomial, "pub fn new(polynomial_size: usize, rotations:")
        start = digits.index("        let twice =")
        end = digits.index("        let padded_rounds =")
        # Erase only the redundant Plan::new rejection tests. These
        # do not write to the inputs or to the plan fields.
        digits = digits[:start] + digits[end:]
        start = digits.index("        polynomial_size\n")
        digits = digits[:start] + digits[digits.index("        Ok(Self {", start):]
        plan = (item(monomial, "pub struct Plan {") + "impl Plan {\n" + digits
                + method(monomial, "pub fn from_field_mask<") + "}\n")
        values = method(field, "fn value(self) -> Self::Value").replace("Self::Value", "u64")
        values += method(item(gold, "impl Zero for Goldilocks {"), "fn zero()")
        body = (
            item(read("snarks/src/virtual_queries.rs"), "pub(crate) fn padded_rows(")
            + item(rounding, "pub fn round_modulus_u128(") + item(rounding, "fn round_wide(")
            + item(monomial, "pub fn switch_public_scalar<") + plan
            + item(monomial, "pub fn initial_accumulator<")
            + item(pbs, "fn public_inputs<") + item(canonical, "fn public_inputs_general<")
            + item(canonical, "fn prefix_inputs<")
        )
        body = body.replace("mono::nand_lut::<F>(cfg.n, cfg.lut_step).map_err(convert)?",
                            "dense_nand_lut::<Goldilocks>(cfg.n)")
        body = re.sub(r"<F: (Prime|NTT)Field>", "", body.replace("mono::", ""))
        body = re.sub(r"\bF\b", "Goldilocks", body).replace("canonical::nand::", "")
        body = body.replace("crate::virtual_queries::", "").replace(".as_into()", " as u128")
        body = re.sub(r'error\("[^"]+"\)', "()", body.replace(".map_err(convert)", ""))
        body = re.sub(r"\bError\b", "()", body)
        body = re.sub(r"\.checked_mul\(2\)\s*\.ok_or_else\(\|\| \(\)\)\?", " * 2", body)
        body = re.sub(r"padded_rows\(rotations.len\(\)\)\s*\.ok_or_else\(\|\| \(\)\)\?",
                      "match padded_rows(rotations.len()) {Some(n) => n, None => return Err(())}", body)
        return ("use std::ops::Sub;\n" + item(gold, "impl Sub<Self> for Goldilocks {")
                + item(traits, "pub trait SubReduce<")
                + item(reductions, "impl SubReduce<GoldilocksModulus> for u64 {")
                + "impl Goldilocks {\n" + values + "}\n" + body)

    def projected_outputs():
        # Instantiate the concrete no-hiding backend's normalize_values
        # default. This keeps each allocation, index, copy and move in
        # the statement and output loops available to Aeneas.
        src = read("snarks/src/packed_pbs/canonical/handoff.rs")
        body = (item(canonical, "fn statement<") +
                item(canonical, "fn normalize_general_statement<"))
        bounds = "F: NTTField,\n    H: Hash + Send + Sync,\n    P: CanonicalPcs<F, H>,"
        if body.count(bounds) != 2 or body.count("<F, H, P>") != 2:
            raise RuntimeError("review handoff specializations")
        body = body.replace(bounds, "F: Copy,").replace("<F, H, P>", "<F>")
        body = body.replace("pp: &P,", "pp: &PublicPcs,")
        loops = src[src.index("pub(super) fn collect_statements<"):src.index("#[cfg(test)]")]
        body += loops.replace("pub(super) ", "pub ")
        default = method(defaults, "fn normalize_values(").replace("normalize_values(",
                                                                    "normalize_values<F>(")
        return ("pub struct PublicPcs;\nimpl PublicPcs {\n" + default + "\n}\n"
                + item(canonical, "struct PublicStatement<F> {")
                + item(canonical, "impl<F: Copy> PublicStatement<F> {")
                + body)

    def ordered_matrices():
        matrix = read("algebra/src/matrix_weighted.rs")
        impl = matrix[matrix.index("impl<F: Field> Matrix<F> {"):matrix.index("pub struct MatrixPair<F>")]
        pair = matrix[matrix.index("impl<F: Field> MatrixPair<F> {"):]
        body = ("impl<F: Field> Matrix<F> {\n"
                + method(impl, "pub fn identity(") + method(impl, "pub fn diagonal(")
                + method(impl, "pub fn width(") + method(impl, "fn column(")
                + method(impl, "pub fn mul_vector(") + method(impl, "pub fn mul(")
                + "}\nimpl<F: Field> MatrixPair<F> {\n"
                + method(pair, "pub fn combine(") + method(pair, "pub fn validate(") + "}\n")
        return re.sub(r'ShapeError\("[^"]*"\)', "ShapeError", body)

    def public_tables():
        # Project successful calls on the classical WHIR backend. Its
        # normalize_values is the pinned identity. The rejection-only
        # PackedTable::new and per-round shape guards may be omitted:
        # the proof derives widths, row indices and lengths separately.
        src = read("snarks/src/packed_key_switch/canonical/protocol/checked.rs")
        matrix = read("algebra/src/matrix_weighted.rs")
        table = matrix[matrix.index("pub struct PackedTable<F>"):matrix.index("pub struct Matrix<F>")]

        def replace_once(text, old, new):
            if text.count(old) != 1:
                raise RuntimeError("review switching adapter: " + old)
            return text.replace(old, new)

        new = replace_once(method(table, "pub fn new("), "        table.validate()?;", "")
        dimensions = (item(keys, "fn input_dimensions<") + item(keys, "fn extraction_tables_dimensions<"))
        # The immutable LUT is computed by the dense NAND routine already
        # verified in wiring. Pass its value at zero to the same formula.
        dimensions = replace_once(dimensions,
            "    let bias = packed_monomial::nand_lut::<F>(cfg.n, 1).map_err(convert)?[0];", "")
        dimensions = replace_once(dimensions, "a:&[F],b:F)", "a:&[F],b:F,bias:F)")
        shared = read("snarks/src/virtual_queries.rs")
        evaluation = (item(shared, "fn lane<") + item(shared, "fn layer<") +
                      item(shared, "pub(crate) fn evaluate<"))
        evaluation = replace_once(evaluation, 'ShapeError("verifier query length")', 'ShapeError')
        funcs = src[src.index("type Endpoint<"):src.index("#[cfg(test)]")]
        funcs = funcs.replace(".map_err(convert)", "")
        funcs = replace_once(funcs, "fn radix<", evaluation + "fn radix<")
        if funcs.count("F: NTTField + Serialize,") != 4:
            raise RuntimeError("review switching helper bounds")
        funcs = funcs.replace("pub(super)", "pub").replace("<F, H, P>", "<F>")
        funcs = funcs.replace("pp: &Parameters<'_, P>", "pp: &View").replace("pp: &P,", "pp: &View,")
        funcs = funcs.replace("F: NTTField + Serialize,\n    H: Hash + Send + Sync,\n    P: CanonicalPcs<F, H>,",
                              "F: Field,")
        funcs = funcs.replace("pp.input.num_vars()", "pp.num_vars").replace("pp.input.width()", "pp.width")
        for word in ("acc", "a"):
            funcs = replace_once(funcs, f"pp.coefficients.normalize_values({word}.to_vec())", word + ".to_vec()")
        funcs = replace_once(funcs, "    let b = pp.coefficients.normalize_values(vec![b])[0];", "")
        funcs = replace_once(funcs, "pp.normalize_values(evaluate(input, query)?)", "evaluate(input, query)?")
        funcs = replace_once(funcs, "pp.normalize_values(reconstruction(input.width(), bits, rows))",
                             "reconstruction(input.width(), bits, rows)")
        if "normalize_values" in funcs:
            raise RuntimeError("review switching normalization")
        # Shared &[&[F]] parameters carry a family of immutable word arrays.
        funcs = funcs.replace("&[&[F]]", "&[Vec<F>]")
        funcs = replace_once(funcs, "accs[i], masks[i]", "&accs[i], &masks[i]")
        funcs = replace_once(funcs, "        query[i].validate(width)?;", "")
        funcs = replace_once(funcs, """    if bits == 0 || bits >= usize::BITS || rows.iter().any(|v| v.len() != input.width()) {
        return Err(error("virtual key-switch digit shape"));
    }""", "")
        funcs = replace_once(funcs, "    value: &[F],", "    value: &[F], bias: F,")
        funcs = replace_once(funcs, "dimensions(vars, width, cfg, acc, a, b)?",
                             "dimensions(vars, width, cfg, acc, a, b, bias)?")
        body = (dimensions + funcs).replace("NTTField", "Field").replace(".map_err(convert)", "")
        body = re.sub(r'error\(\s*"[^"]*",?\s*\)', "ShapeError", body)
        return (
            "pub mod endpoints {\nuse super::*;\n"
            + item(keys, "pub struct Config {")
            + "pub struct View { pub num_vars:usize, pub width:usize }\n"
            + item(table, "pub struct PackedTable<F>")
            + "impl<F: Field> PackedTable<F> {\n" + new
            + method(table, "pub fn width(") + method(table, "pub fn num_vars(")
            + method(table, "pub fn values(") + "}\n"
            + body + "}\n"
        )

    def prefix_checks():
        # Retain the exact two projections of the terminal result and the
        # gate-ordered rows. Vec<F>::as_ref returns its contents. In the PBS
        # specialization the PCS normalizer is the identity. The shape record
        # supplies the two sizes read by final_answers.
        src = read("snarks/src/packed_monomial/canonical/prefix.rs")
        pbs = read("snarks/src/packed_pbs/canonical/prefix_checks.rs")
        org = read("snarks/src/packed_monomial/canonical.rs")
        types = (item(org, "pub struct FusedPrefixMonomialProof<F>").replace(
            "pub product: ZeroProof<F>", "pub product: ()")
            + one(src, r"^pub\(super\) type Queries<F> = .*?^\);"))
        # The callback includes Rust's all-zero fast path and the native
        # length-1024 transform. Its input contains exactly one half.
        fft = item(src, "fn initial_spectrum<")
        before = fft.index("    ntt_table::<F>")
        after = fft.index("    let mut h0", before)
        fft = fft[:before] + fft[after:]
        for v in ("h0", "h1"):
            old = ("    if " + v + ".iter().any(|v| !v.is_zero()) {\n"
                   "        native.transform_slice(&mut " + v + ");\n    }")
            if fft.count(old) != 1:
                raise RuntimeError("review spectrum callback")
            fft = fft.replace(old, f"    {v} = spectrum.transform({v});")
        methods = (item(src, "fn sum_pair<") + item(src, "pub fn prefix_gt_round_queries<")
                   + item(src, "pub fn sum_all_rounds_query<") + fft + item(src, "fn evaluate_half<")
                   + item(src, "pub fn eval_init_ntt_at_query<")
                   + item(src, "fn concatenate<") + item(src, "pub fn fold_gate_vectors_with_pairs<") + item(src, "fn with_prior<")
                   + item(src, "fn gate_values<"))
        methods = methods.replace("usize::BITS as usize", "64usize")
        for name in ("initial_spectrum", "eval_init_ntt_at_query", "gate_values"):
            methods = methods.replace("fn " + name + "<F: NTTField>(",
                                      "fn " + name + "<F: PrimeField>(spectrum: &impl Spectrum<F>,")
        methods = (methods.replace("initial_spectrum(poly_size", "initial_spectrum(spectrum,poly_size")
                   .replace("eval_init_ntt_at_query(\n", "eval_init_ntt_at_query(spectrum,\n")
                   .replace("gate_values<F: PrimeField>(", "gate_values<F: PrimeField>(root: F,")
                   .replace("plan.evaluate_delta(width, query)", "folded(plan, width, root, query, true)"))
        bounds = ("where\n    F: NTTField + Serialize,\n    H: Hash + Send + Sync,\n"
                  "    P: CanonicalPcs<F, H>,\n")
        check = item(src, "fn group_values<") + item(src, "pub(super) fn terminal<")
        last = item(pbs, "pub(super) fn final_answers<")
        if (bounds not in check or bounds not in last or check.count("pp.normalize_values(") != 6
                or last.count("pp.normalize_values(") != 1):
            raise RuntimeError("review V17 PCS adapter")
        check = (check.replace(bounds + "    A: AsRef<[F]>,\n", "")
                 .replace("<F, H, P, A>(", "<F: PrimeField>(spectrum: &impl Spectrum<F>,root:F,", 2)
                 .replace("initials: &[A]", "initials: &[Vec<F>]")
                 .replace("pp: &P,", "width: usize,", 1)
                 .replace("pp: &P,", "width: usize,dim: usize,")
                 .replace("let dim = pp.num_vars();", "")
                 .replace("initials[i].as_ref()", "&initials[i]")
                 .replace("gate_values(\n", "gate_values(root,spectrum,\n")
                 .replace("group_values::<F, H, P, A>(plans, initials, pp,",
                          "group_values(spectrum, root, plans, initials, width,"))
        last = (last.replace(bounds, "").replace("<F, H, P>", "<F: PrimeField>")
                .replace("shape: &acc::Shape,", "poly_size:usize,padded:usize,")
                .replace("pp: &P,", "width: usize,")
                .replace("shape.polynomial_size()", "poly_size").replace("shape.padded_rounds()", "padded")
                .replace("mono::canonical::", ""))
        methods += (item(src, "fn check_widths<") + item(src, "fn check_rows<")
                    + item(src, "pub(super) fn checked_groups<"))
        methods += check + item(pbs, "fn difference<") + item(pbs, "fn final_value<") + last
        methods = (methods.replace("pub(super) ", "").replace("let width = pp.width();", "")
                   .replace("pp.normalize_values(", "(").replace(".map_err(convert)", "")
                   .replace("crate::virtual_queries::evaluate", "evaluate"))
        methods = re.sub(r'error\(\s*"[^"]*",?\s*\)', "ShapeError", methods)
        return ("pub trait Spectrum<F>{fn transform(&self, v: Vec<F>) -> Vec<F>;}\n"
                + types + methods)

    def monomial_checks():
        src = read("snarks/src/packed_monomial/evaluation.rs")
        org = read("snarks/src/packed_monomial/canonical.rs")
        rel = read("snarks/src/packed_relation.rs")
        stage = read("snarks/src/virtual_schedule.rs")
        # Specialize the root lookup and validation to successful calls on
        # 1024-point Goldilocks plans. public_root checks its canonical value.
        # No root, query coordinate or proof word is supplied by the prover
        # in place of the plan. Only the product proof field is unused here.
        if ("value != 455906449640507599" not in item(src, "fn public_root<")
                or "folded(plan, width, root, query, delta)" not in item(src, "pub(super) fn public_value<")
                or "public_value(self, width, query, false)" not in method(monomial, "pub fn evaluate<")):
            raise RuntimeError("review native public root")
        plan = item(monomial, "pub struct Plan {")
        functions = item(monomial, "fn power<") + item(src, "fn exponent(")
        functions += "".join(item(src, "fn " + name + "<") for name in (
            "base", "mix", "fold_phase", "fold_one", "subtract", "active_row", "rows", "folded"))
        functions = functions.replace("crate::virtual_queries::evaluate", "evaluate")
        types = item(org, "pub struct VirtualCmuxDeferredProof<F>").replace(
            "pub product: ZeroProof<F>", "pub product: ()")
        types += one(rel, r"^pub type DeferredClaims<F> = [^\n]+;").replace(
            "algebra::matrix_weighted::", "")
        types += one(org, r"^pub type VirtualCmuxMonoClaims<F> = .*?^\);").replace(
            "crate::packed_relation::", "")
        functions += (item(stage, "pub(crate) fn singleton<")
                      + item(rel, "pub(crate) fn single_claim<").replace(
                          "    use crate::virtual_schedule::singleton;", "").replace(
                          "algebra::matrix_weighted::", ""))
        terminal = item(org, "fn fused_terminal<")
        bounds = ("where\n    F: NTTField + Serialize,\n    H: Hash + Send + Sync,\n"
                  "    P: CanonicalPcs<F, H>,\n")
        if bounds not in terminal or terminal.count("pp.normalize_values(") != 2:
            raise RuntimeError("review monomial terminal adapter")
        terminal = (terminal.replace(bounds, "").replace("<F, H, P>", "<F: PrimeField>")
                    .replace("    pp: &P,", "    width: usize, root: F,")
                    .replace("    use crate::packed_relation::single_claim;", "")
                    .replace("    let width = pp.width();", "").replace("pp.normalize_values(", "(")
                    .replace("plan.evaluate(width, query)?", "folded(plan, width, root, query, false)?")
                    .replace("crate::virtual_schedule::singleton", "singleton"))
        functions += (item(org, "fn project_half_queries<").replace(
            "    use algebra::matrix_weighted::Matrix;", "")
            + item(org, "fn reconstruct_virtual_monomial_terminal<") + terminal)
        functions = functions.replace(".map_err(convert)", "").replace("NTTField", "Field")
        functions = re.sub(r'error\(\s*"[^"]*",?\s*\)', "ShapeError", functions)
        return ("pub mod mono {\nuse super::*;\nuse super::endpoints::{PackedTable, evaluate};\n"
                + plan + types + functions + prefix_checks() + "}\n")

    def accumulator_checks():
        src = read("snarks/src/packed_accumulator.rs")
        # The Charon call carries the same two public oracles. Retain the
        # backend width and the copied endpoints on WHIR's identity path.
        # validate_values may reject before the check, never after success.
        oracle = "    sources: &[CanonicalVerifierOracle<'_, H::Output, P>; 2],"
        bounds = ("where\n    F: PrimeField + Serialize,\n    H: Hash + Send + Sync,\n"
                  "    P: CanonicalPcs<F, H>,\n")
        view = item(src, "fn cmux_public<")
        checks = item(src, "fn accepted_cmux<")
        if view.count(oracle) != 1 or checks.count(oracle) != 1 or bounds not in view or bounds not in checks:
            raise RuntimeError("review accumulator backend")
        view = view.replace(oracle, "    width: usize,").replace("    let pp = sources[0].parameters;", "")
        if view.count("pp.normalize_values(") != 2:
            raise RuntimeError("review accumulator normalization")
        view = view.replace("pp.normalize_values(", "(").replace("pp.width()", "width")
        checks = checks.replace(oracle, "")
        checks, count = re.subn(
            r"    for v in &proof\.(input_acc_values|sum_product_values) \{\s*"
            r"sources\[[01]\]\.parameters\.validate_values\(v\)\.map_err\(convert\)\?;\s*\}", "", checks)
        if count != 2:
            raise RuntimeError("review virtual accumulator validation")
        claims = (view + checks).replace(bounds, "").replace("<F, H, P>", "<F: PrimeField>")
        types = (item(src, "pub struct Shape {") + "impl Shape {\n"
                 + method(src, "fn coefficient_variables(") + method(src, "fn row_variables(") + "}\n"
                 + item(src, "pub struct VirtualCmuxProof<F>")
                 + one(src, r"^pub type DeferredClaims<F> = [^\n]+;")
                 + one(src, r"^pub type VirtualCmuxDeferredClaims<F> = .*?^\);"))
        code = types + "".join(item(src, "fn " + name + "<") for name in (
            "zero", "selector", "select_row", "clear_bits", "carries", "append_shifts", "row_weight",
            "matching_width",
            "endpoint_halves", "weighted_halves", "sum_shifts", "check_virtual_cmux",
            "virtual_cmux_queries")) + claims
        code = code.replace(".map_err(convert)", "").replace("crate::virtual_queries::evaluate", "evaluate")
        code = re.sub(r'error\(\s*"[^"]*",?\s*\)', "ShapeError", code)
        return ("pub mod cyclic {\nuse super::*;\nuse super::endpoints::{PackedTable, evaluate};\n"
                + code + "}\n")

    def interpolation():
        sc = read("sumcheck/src/verifier.rs")
        packed = read("sumcheck/src/packed.rs")
        matrix = read("algebra/src/matrix_weighted.rs")
        impl = matrix[matrix.index("pub struct Matrix<F>"):matrix.index("pub struct MatrixPair<F>")]
        zero = read("sumcheck/src/packed_zero.rs")
        # The selected entry passes a no-op, also forwarded after each later
        # round. Keep these assertions next to the callback specialization.
        if ("verify_with_rounds(trans, shape, proof, |_, _, _| Ok(()))" not in item(zero, "pub fn verify<")
                or "|t, i, pair| after_challenge(t, i + 1, pair)" not in item(zero, "pub fn verify_with_rounds<")
                or "after_challenge(trans, 0, &pair)?;" not in item(zero, "pub fn verify_with_rounds<")
                or "verify_rounds(trans,shape.width,claimed_sum.to_vec(),&proof.rounds,after_challenge,)"
                not in "".join(item(packed, "pub fn verify_with_rounds<").split())):
            raise RuntimeError("review packed ZeroCheck callback specialization")
        rounds = (item(packed, "fn verify_rounds<")
                  .replace("trans: &mut Transcript<F>", "trans: &mut T")
                  .replace("    mut after_challenge: T,\n", "")
                  .replace("F: PrimeField + Serialize,", "F: PrimeField,")
                  .replace("T: FnMut(&mut Transcript<F>, usize, &MatrixPair<F>) -> Result<(), Error>,",
                           "T: Feedback<F>,")
                  .replace("        after_challenge(trans, round, &pair)?;\n", "")
                  .replace(".map_err(shape_error)?", "?"))
        # Instantiate the verifier at the atomic transcript, with the identity
        # callback of zero::verify. Erase fallible validation guards unrelated
        # to these successful paths. Keep the degree, dimensions, check,
        # messages, challenge counts, claim computation and equality test.
        def atomic(src):
            return (src.replace("trans: &mut Transcript<F>", "trans: &mut T")
                       .replace("F: PrimeField + Serialize", "F: PrimeField")
                       .replace(".map_err(shape_error)?", "?")
                       .replace("packed::", "")
                       .replace("T: FnMut(&mut Transcript<F>, usize, &MatrixPair<F>) -> Result<(), Error>,",
                                "T: Feedback<F>,")
                       .replace("    after_challenge: T,\n", "")
                       .replace("    mut after_challenge: T,\n", "")
                       .replace("        after_challenge,\n", "")
                       .replace("    after_challenge(trans, 0, &pair)?;\n", "")
                       .replace("        |t, i, pair| after_challenge(t, i + 1, pair),\n", ""))
        def specialize(src):
            return atomic(src).replace("<F: PrimeField>", "<F: PrimeField, T: Feedback<F>>", 1)
        def replace_once(src, old, new):
            if src.count(old) != 1:
                raise RuntimeError("review atomic verifier specialization: " + old)
            return src.replace(old, new)
        def with_shape(src):
            return replace_once(src, 'v1", shape);', 'v1", shape);').replace(
                'trans.append_message(b"packed ', 'trans.append_shape(b"packed ', 1)
        validation = method(packed, "pub fn validate(")
        if not re.search(r"let round_degree =\s*round_degree\(self.width, &self.terms\)\.ok_or_else", validation
                         ) or not validation.rstrip().endswith("Ok(round_degree)\n    }"):
            raise RuntimeError("review packed shape degree")
        checked = method(packed, "pub fn evaluate(")
        if not checked.rstrip().endswith("Ok(evaluate_terms(self.width, &self.terms, factors))\n    }"):
            raise RuntimeError("review packed shape expression")
        claimed = with_shape(specialize(item(packed, "fn bind<"))).replace(
            'trans.append_message(b"packed claimed sum", &claim);',
            'trans.append_claim(b"packed claimed sum", claim);')
        check_packed = atomic(item(packed, "pub fn verify_with_rounds<"))
        shape = with_shape(specialize(item(zero, "fn bind<"))).replace("fn bind<", "fn zero_bind<")
        samples = specialize(item(zero, "fn sample_points<"))
        first = specialize(item(zero, "fn first_challenges<"))
        def choose(src):
            return replace_once(src[:src.index("    } else {", src.index("trans.uses_atomic_zerocheck()"))],
                                "if trans.uses_atomic_zerocheck() {", "{") + "    }\n}\n"
        samples = choose(samples).replace(
            '.checked_mul(variables)\n            .expect("trusted equality geometry")', '*variables')
        # The selected reduction passes false. Specialize the literal
        # non-batch label, preserving the atomic matrix and row counts.
        if 'first_challenges(trans, k, false)' not in item(zero, 'fn reduce<'):
            raise RuntimeError("review atomic first challenge")
        first = replace_once(first, """        let values = if batch {
            trans.get_vec_challenge(b"packed batch zero atomic first coins v4", count)
        } else {
            trans.get_vec_challenge(b"packed zero atomic first coins v4", count)
        };""", "        let values = trans.get_vec_challenge(atomic_label, count);")
        first = choose(replace_once(first, "    } else if batch {", "    } else {"))
        first = replace_once(first, "    {\n        let matrix_len", (
            '    let atomic_label: &[u8] = b"packed zero atomic first coins v4";\n'
            '    {\n        let matrix_len'))
        first = first.replace('.checked_mul(width).expect("trusted mixing geometry")', ' * width')
        first = first.replace('.checked_add(width)\n            .expect("trusted first-round geometry")', '+width')
        reduce = specialize(item(zero, "fn reduce<")).replace(
            'trans.append_message(b"packed zero first message", &first);',
            'trans.append_matrix(b"packed zero first message", first);')
        driver = replace_once(atomic(item(zero, "pub fn verify_with_rounds<")),
                              'let degree = bind(trans, shape)?;', 'let degree = zero_bind(trans, shape)?;')
        driver = driver.replace('fn verify_with_rounds<', 'fn verify_zero<')
        driver = driver.replace('Result<ZeroSubclaim<F>, Error>',
                                'Result<(MatrixPair<F>, PackedSubclaim<F>, Vec<F>), Error>')
        # Avoid the backend model of Vec::extend. Expose the head and tail
        # separately, assemble the returned vector as List.cons in Lean.
        driver = replace_once(driver, """    let mut query = vec![pair];
    query.extend(subclaim.query);
    Ok(ZeroSubclaim {
        query,
        expected: subclaim.expected,
        equality,
    })""", "    Ok((pair, subclaim, equality))")
        drivers = (
            item(packed, "pub struct PackedProof<")
            + item(zero, "pub struct ZeroProof<")
            + item(zero, "pub struct ZeroSubclaim<")
            + "impl<F: PrimeField> PackedShape<F>{\n"
              "  pub fn validate(&self) -> Result<usize, Error> {\n"
              "    let Some(d) = round_degree(self.width, &self.terms) else { return Err(ShapeError); };\n"
              "    Ok(d)\n  }\n"
              "  pub fn evaluate(&self, factors:&[Vec<F>])->Result<Vec<F>, Error>{\n"
              "    Ok(evaluate_terms(self.width, &self.terms, factors))\n  }\n}\n"
            + item(zero, "impl<F: PrimeField> ZeroSubclaim<F>")
            + claimed + check_packed + shape + samples + first + reduce + driver)
        # Both batched verifiers dispatch to this same implementation. The
        # callback runs verify_zero above and returns the assembled subclaim.
        # normalize_values dispatches to the pinned identity for this PCS.
        prot = read("snarks/src/packed_key_switch/canonical/protocol.rs")
        folded = read("snarks/src/packed_key_switch/canonical/protocol/folded.rs")
        def fold_method(name):
            code = item(folded, name)
            code = replace_once(code, "    pcs: &P,\n", "")
            return replace_once(code, """    F: NTTField + Serialize,
    H: Hash + Send + Sync,
    P: CanonicalPcs<F, H>,""", "    F: PrimeField,")
        factors = fold_method("fn factors<")
        factors = replace_once(factors, "fn factors<F, H, P>", "fn product_factors<F>")
        factors = replace_once(factors, "pcs.normalize_values(row)", "row")
        shared = fold_method("pub(crate) fn verify_shared<")
        shared = replace_once(shared, "fn verify_shared<F, H, P>",
                              "fn verify_shared<F, R: ProductReader<F>>")
        shared = shared.replace("trans: &mut Transcript<F>", "trans: &mut R")
        shared = replace_once(shared, "factors::<F, H, P>(pcs, ", "product_factors(")
        shared = replace_once(shared, "packed_zero::verify(trans, shape, ", "trans.verify(shape, ")
        shared = shared.replace("sumcheck::error::Error", "Error")
        weights = item(folded, "pub(crate) fn fold_weights<")
        weights = weights.replace("trans: &mut Transcript<F>", "trans: &mut T").replace(
            "<F: Field>", "<F: Field, T: Feedback<F>>")
        drivers += (
            item(prot, "pub struct SharedKeyFoldedRelationProof<F>")
            + "pub trait ProductReader<F> { fn verify(&mut self, shape: &PackedShape<F>, "
              "proof: &ZeroProof<F>)->Result<ZeroSubclaim<F>,Error>; }\n"
            + item(folded, "fn powers<") + weights
            + item(folded, "fn folded_lane<") + item(folded, "fn folded_row<")
            + factors + shared
        )
        routines = (
            item(packed, "pub struct PackedShape<")
            + item(packed, "pub struct PackedSubclaim<")
            + item(packed, "fn larger_arity(")
            + item(packed, "pub fn paired_products<")
            + item(packed, "fn round_degree<")
            + item(zero, "fn add_equality(")
            + item(zero, "fn reduced_shape<")
            + item(packed, "pub(crate) fn proof_dimensions<")
            + item(packed, "pub(crate) fn check_round<")
            + "".join(item(packed, "fn " + f + "<") for f in (
                "max_degree", "term_value", "lane_value", "evaluate_terms", "round_values"))
            + "".join(item(zero, "fn " + f + "<") for f in (
                "terminal_check", "check_first", "boundary_zero", "coin_row", "equality_rows",
                "matrix_row", "propagate", "mixing_column", "equality_column", "accumulate_column",
                "evaluate_public_equality", "row_claim", "first_claim"))
            + rounds + drivers)
        routines = re.sub(r'reject\("[^"]*"\)', 'ShapeError', routines.replace("packed::", ""))
        queries = read("snarks/src/virtual_queries.rs")
        point = item(queries, "pub(crate) fn point<")
        point = replace_once(point, "<F: PrimeField>", "<F: PrimeField, T: Feedback<F>>")
        point = replace_once(point, "trans: &mut Transcript<F>", "trans: &mut T")
        point = replace_once(point, "label: &'static [u8]", "label: &[u8]")
        routines += point + item(queries, "pub(crate) fn visit_gates<")
        return (
            "use std::ops::{Add, AddAssign, SubAssign, Sub, Mul, MulAssign, Div, Neg};\n"
            "pub trait Field: Copy + PartialEq + Add<Output=Self> + AddAssign + SubAssign + Sub<Output=Self> + "
            "Mul<Output=Self> + MulAssign + Div<Output=Self> + Neg<Output=Self> {\n"
            "    fn zero() -> Self;\n    fn one() -> Self;\n}\n"
            "pub use Field as PrimeField;\n"
            + item(sc, "fn field_factorial<")
            + item(sc, "fn interpolate_off_nodes<")
            + item(sc, "pub(crate) fn interpolate_uni_poly<")
            + item(packed, "fn lagrange_coefficient<")
            + item(packed, "pub fn lagrange_weights<")
            + "pub struct ShapeError;\n"
            + "#[derive(Clone)]\n" + item(matrix, "pub struct Matrix<F>")
            + "#[derive(Clone)]\n" + item(matrix, "pub struct MatrixPair<F>")
            + "impl<F: Field> Matrix<F> {\n"
            + method(impl, "pub fn new(")
            + method(impl, "pub fn validate(").replace('ShapeError("matrix dimensions")', 'ShapeError')
            + method(impl, "pub fn values(")
            + "}\n"
            + item(packed, "pub fn challenge_pair<")
            + "pub type Error = ShapeError;\n"
            + "pub trait Feedback<F>{fn append_message(&mut self, label:&[u8], value:&Vec<F>);"
              "fn append_shape(&mut self, label:&[u8], value:&PackedShape<F>);"
              "fn append_matrix(&mut self, label:&[u8], value:&[Vec<F>]);"
              "fn append_claim(&mut self, label:&[u8], value:&[F]);"
              "fn get_vec_challenge(&mut self, label:&[u8], length:usize)->Vec<F>;}\n"
            + routines + public_tables() + ordered_matrices() + accumulator_checks() + monomial_checks()
        )

    def stack_log():
        # Both hash invocations use the concrete backend's digest bytes.
        # Keep the shared base parameter and the successful context return.
        pcs = item(lookup_mult, "struct StackedVirtualPcs<")
        method_src = method(lookup_mult, "fn context(&self) -> Result<H::Output, Self::Error>")
        if method_src.count("self.base.context().map_err(convert)?") != 1:
            raise RuntimeError("stacked parameter context changed")
        ctx = method_src.replace("Self::Error", "Error").replace(".map_err(convert)", "")
        return (
            "pub trait Hash: Sized {\n"
            "    type Output: AsRef<[u8]>;\n"
            "    fn new() -> Self;\n"
            "    fn update_hash_value(&mut self, input: &[u8]);\n"
            "    fn output_reset(&mut self) -> Self::Output;\n"
            "}\n"
            "pub struct Error;\n"
            "pub struct Commitment<O> {pub root:O}\n"
            "pub trait Base<D> {fn context(&self)->Result<D,Error>;}\n"
            + pcs + ctx.replace("fn context(&self)", "fn context<H:Hash,P:Base<H::Output>>("
                                "this:&StackedVirtualPcs<'_,P>)").replace("self.", "this.")
            + item(lookup_mult, "fn stacked_virtual_slot_commitments<")
        )

    def nodes():
        return (
            "pub trait Hash: Sized {\n"
            "    type Output: AsRef<[u8]>;\n"
            "    fn new() -> Self;\n"
            "    fn update_hash_value(&mut self, input: &[u8]);\n"
            "    fn output_reset(&mut self) -> Self::Output;\n"
            + method(hashes, "fn hash_internal_node(")
            + "}\n"
        )

    def fixed():
        # The codec contract is applied to both bincode buffer paths.
        # A failed fallback allocation or serialization has no normal return.
        src = item(whir, "fn hash_value_fixed<")
        for before, after in [
                ("    let cfg = bincode::config::standard().with_fixed_int_encoding();\n", ""),
                ("bincode::serde::encode_into_slice(value, &mut stack_buf, cfg)",
                 "value.encode_into_slice(&mut stack_buf)"),
                ('bincode::serde::encode_to_vec(value, cfg).expect("WHIR hash serialization")',
                 "value.encode_to_vec()")]:
            if src.count(before) != 1:
                raise RuntimeError("unexpected bincode serialization interface")
            src = src.replace(before, after)
        # The normal and fixed helpers have identical control and buffer
        # handling after specializing the two Serialize methods to a codec.
        standard = item(whir, "fn hash_value<")
        for before, after in [
                ("fn hash_value<", "fn hash_value_fixed<"),
                ("bincode::serde::encode_into_slice(value, &mut stack_buf, bincode::config::standard())",
                 "value.encode_into_slice(&mut stack_buf)"),
                ('bincode::serde::encode_to_vec(value, bincode::config::standard())\n'
                 '            .expect("WHIR hash serialization")', "value.encode_to_vec()")]:
            if standard.count(before) != 1:
                raise RuntimeError("unexpected standard hash operation")
            standard = standard.replace(before, after)
        if standard.split() != src.split():
            raise RuntimeError("parameter hash helpers diverged")

        # Matrix context hashes serialize the tagged pair directly to Vec.
        # Only successful serde calls have a value in the codec.
        matrix = method(dispatch, "pub fn context_digest<")
        for before, after in [
                ("pub fn context_digest<H: Hash>(&self)",
                 "pub fn matrix_digest<H: Hash, T: Serialize>(value: &T)"),
                ('bincode::serde::encode_to_vec(\n'
                 '            &(b"HasteBoots matrix-weighted WHIR v1".as_slice(), self),\n'
                 '            bincode::config::standard(),\n'
                 '        )\n'
                 '        .expect("WHIR context serialization")', "value.encode_to_vec()")]:
            if matrix.count(before) != 1:
                raise RuntimeError("unexpected matrix context hash operation")
            matrix = matrix.replace(before, after)
        src += matrix

        # Keep the suite match, including both SHAKE selectors. The other
        # branches are outside this instantiation and have no SHAKE output.
        descriptor = method(profile, "pub fn id(")
        for before, after in [
                ("pub fn id(&self) -> Digest512", "pub fn id<H: Hash>(&self) -> Option<H::Output>"),
                ('bincode::serde::encode_to_vec(\n'
                 '            (b"HasteBoots classical profile v1", self),\n'
                 '            bincode::config::standard(),\n'
                 '        )\n'
                 '        .expect("serializable profile")', "self.value.encode_to_vec()"),
                ("<Shake256Hash as Hash>::new()", "H::new()"),
                ("h.output_reset()\n            }\n            HashSuite::Blake3",
                 "Some(h.output_reset())\n            }\n            HashSuite::Blake3"),
                ('{\n                let mut h = <Blake3Hash as Hash>::new();\n'
                 '                h.update_hash_value(&bytes);\n                h.output_reset()\n'
                 '            }', 'None,'),
                ("Digest512(Sha512::digest(bytes).into())", "None")]:
            if descriptor.count(before) != 1:
                raise RuntimeError("unexpected profile hash operation " + before)
            descriptor = descriptor.replace(before, after)
        src += (item(profile, "pub enum HashSuite {")
                + "pub struct Descriptor<'a, T> { pub merkle_suite: &'a str, pub value: &'a T }\n"
                + "impl<'a, T: Serialize> Descriptor<'a, T> {\n"
                + method(profile, "pub fn hash_suite(") + descriptor + "}\n")
        return (
            "pub trait Hash: Sized {\n"
            "    type Output;\n"
            "    fn new() -> Self;\n"
            "    fn update_hash_value(&mut self, input: &[u8]);\n"
            "    fn output_reset(&mut self) -> Self::Output;\n"
            "}\n"
            "pub trait Serialize {\n"
            "    fn encode_into_slice(&self, buf: &mut [u8]) -> Result<usize, ()>;\n"
            "    fn encode_to_vec(&self) -> Vec<u8>;\n"
            "}\n" + src
        )

    def table_checks():
        def replace(s, before, after, count=1):
            if s.count(before) != count:
                raise RuntimeError("unexpected table opening operation " + before)
            return s.replace(before, after)

        decl = item(whir, "struct RoundTables<")
        counts = item(whir, "fn check_table_counts<")
        join = item(whir, "fn join_table_blocks<")
        code = counts + join
        base = item(whir, "fn hash_base_block<")
        column = item(whir, "fn hash_lift_column_leaf<")
        members = item(whir, "fn hash_table_block<")
        worker = item(whir, "fn table_hashes<") + item(whir, "fn verify_table_group<")
        leaf = replace(base, "hash_value_fixed::<H, _>", "H::encode_base")
        leaf += replace(column, "hash_value_fixed::<H, _>", "H::encode_column")
        src = leaf + replace(members, "hash_value_fixed::<H, _>", "H::encode_column") + worker
        src = replace(src, "F: Serialize, H: Hash", "F, H: Hash<F>", 3)
        src = replace(src, "F: Copy + Serialize, H: Hash + Send + Sync", "F: Copy, H: Hash<F>")
        src = replace(src, "F: Copy + Serialize, H: Hash", "F: Copy, H: Hash<F>")
        src = replace(src, "MerkleTree::<H>::check_multi", "H::check_multi")
        src = table_errors(whir, code + src)
        return (
            "pub enum Error { " + ", ".join(TABLE_ERRORS) + " }\n"
            + item(tree, "pub struct MerkleMultiProof<O> {")
            + decl + "pub trait Hash<F> {\n"
            "    type Output;\n"
            "    fn encode_base(v: &(&[u8; 4], &Self::Output, u32, u64, &[F])) -> Self::Output;\n"
            "    fn encode_column(v: &(&[u8; 4], &Self::Output, u64, &[F])) -> Self::Output;\n"
            "    fn check_multi(root: &Self::Output, depth: usize, ids: &[usize],\n"
            "        digests: &[Self::Output], proof: &MerkleMultiProof<Self::Output>) -> bool;\n"
            "}\n" + src
        )

    def table_roots():
        plain = item(whir, "fn compute_plain_bound_root_for<")
        lifted = item(whir, "fn compute_lift_bound_root_for<")
        if plain.count("hash_value_fixed::<H, _>") != 1 or lifted.count(
                "|fields| hash_value_fixed::<H, _>(&fields)") != 2:
            raise RuntimeError("unexpected table binding interface")
        plain = plain.replace("hash_value_fixed::<H, _>", "H::group")
        lifted = lifted.replace("hash_value_fixed::<H, _>", "H::single", 1).replace(
            "hash_value_fixed::<H, _>", "H::group")
        return (
            "pub struct Error;\n"
            + item(whir, "pub struct Commitment<O> {")
            + "pub trait Hash {\n"
            "    type Output: Copy + PartialEq;\n"
            "    fn single(t: &(&[u8], &Self::Output, &Self::Output)) -> Self::Output;\n"
            "    fn group(t: &(&[u8], &Self::Output, &Self::Output, u32, u32)) -> Self::Output;\n"
            "}\n" + plain + item(whir, "fn bind_lift_root<") + lifted
            + item(whir, "fn verify_table_roots<")
        )

    def leaf():
        src = item(whir, "fn hash_ext_block<")
        for before, after in [
                ("E: Serialize, H: Hash", "E, H: Hash<E>"),
                ("hash_value_fixed::<H, _>", "H::hash_value_fixed")]:
            if src.count(before) != 1:
                raise RuntimeError("unexpected extension hash interface")
            src = src.replace(before, after)
        return (
            "pub trait Hash<E> {\n"
            "    type Output;\n"
            "    fn hash_value_fixed(value: &(&[u8; 4], &Self::Output, u32, u64, &[E])) -> Self::Output;\n"
            "}\n" + src
        )

    def opening():
        src = item(whir, "fn verify_ext_opening<")
        for before, after in [
                ("E: Serialize, H: Hash + Send + Sync", "E, H: Hash<E>"),
                ("hash_ext_block::<E, H>", "H::hash_ext_block"),
                ("MerkleTree::<H>::check_multi", "H::check_multi")]:
            if src.count(before) != 1:
                raise RuntimeError("unexpected extension leaf interface")
            src = src.replace(before, after)
        return (
            "pub struct Error;\n"
            + item(tree, "pub struct MerkleMultiProof<O> {")
            + item(whir, "pub struct LiftExtMultiOpening<E, O> {")
            + "pub trait Hash<E> {\n"
            "    type Output;\n"
            "    fn hash_ext_block(ctx: &Self::Output, round: usize, index: usize, "
            "block: &[E]) -> Self::Output;\n"
            "    fn check_multi(root: &Self::Output, depth: usize, indices: &[usize], "
            "leaves: &[Self::Output], aux: &MerkleMultiProof<Self::Output>) -> bool;\n"
            "}\n" + src
        )

    def claims():
        return (
            "use core::ops::{Add, Mul, Sub};\n"
            "pub trait Field: Copy + Add<Output=Self> + Sub<Output=Self> + Mul<Output=Self> {\n"
            "    fn zero() -> Self;\n    fn one() -> Self;\n}\n"
            + item(tree, "pub struct MerkleMultiProof<O> {")
            + item(whir, "pub struct SharedZkMaskOpening<")
            + item(whir, "pub struct LiftZkOpening<")
            + item(whir, "fn shared_claim<")
            + item(whir, "fn lift_mix<")
            + item(whir, "fn lift_claim<")
        )

    def division():
        # The addition chain for Goldilocks inversion only instantiates
        # PowReduce at u64 exponents. Resolve the primitive num_traits
        # methods in that single monomorphization.
        power = item(reductions, "impl<E> PowReduce<GoldilocksModulus, E> for u64")
        for old, new in [
            ("impl<E> PowReduce<GoldilocksModulus, E> for u64\nwhere\n    E: UnsignedInteger,",
             "impl PowReduce<GoldilocksModulus, u64> for u64"),
            ("mut exp: E,", "mut exp: u64,"),
            ("exp.is_zero()", "exp == 0"),
            ("exp.is_one()", "exp == 1"),
            ("E::BITS", "u64::BITS"),
            ("!(exp & E::one()).is_zero()", "(exp & 1) != 0")]:
            if power.count(old) != 1:
                raise RuntimeError("unexpected exponentiation primitive")
            power = power.replace(old, new)
        return (
            "use modulus::GOLDILOCKS_P as P;\n"
            + item(modulus, "pub fn to_canonical_u64(")
            + item(traits, "pub trait PowReduce<")
            + item(traits, "pub trait InvReduce<")
            + item(traits, "pub trait DivReduce<")
            + "use std::ops::Div;\n"
            + item(gold, "impl Div<Self> for Goldilocks {")
            + "mod inverse {\n    use super::*;\n" + power
            + item(modulus, "fn square(") + item(modulus, "fn mul(")
            + item(modulus, "fn exp_acc<") + item(modulus, "fn try_inverse(")
            + item(reductions, "impl InvReduce<GoldilocksModulus> for u64 {")
            + item(reductions, "impl DivReduce<GoldilocksModulus> for u64 {")
            + "}\n"
        )

    def forward_coordinates():
        # Retain the actual two coordinate accessors and replace just the
        # generic Fn argument by its checked, mutable-slice trait adapter.
        driver = item(dispatch, "fn ntt_coordinates<")
        if driver.count("impl Fn(&mut [F])") != 1:
            raise RuntimeError("unexpected coordinate transform callback")
        return (
            "pub trait Field: Copy { fn zero() -> Self; }\n"
            "pub trait AbstractExtensionField<Base: Field>: Copy {\n"
            "    const D: usize;\n    fn as_base_slice(&self) -> &[Base];\n"
            "    fn with_base_component(self, d: usize, value: Base) -> Self;\n}\n"
            "#[derive(Clone, Copy)]\n"
            + item(binomial, "pub struct BinomialExtensionField<")
            + "impl<F: Field, const D: usize> AbstractExtensionField<F>\n"
              "    for BinomialExtensionField<F, D> {\n"
            + one(binomial, r"^    const D: usize = [^;]+;$") + "\n"
            + method(binomial, "fn as_base_slice(")
            + method(binomial, "fn with_base_component(") + "}\n"
            + item(dispatch, "fn copy_coordinate<")
            + item(dispatch, "trait LaneTransform<")
            + item(dispatch, "fn sweep_coordinates<")
            + driver.replace("impl Fn(&mut [F])", "impl LaneTransform<F>")
        )

    def weights_driver():
        # The fallback is the entire suffix after the fast return. Model its
        # result arbitrarily. The proof eliminates this call for valid inputs.
        run = item(batch, "fn sparse_weights<")
        fallback = "    let mut weights = Vec::with_capacity(stages.len());"
        if run.count(fallback) != 1:
            raise RuntimeError("unexpected fallback in the sparse verifier")
        fast = run.split(fallback)[0]
        for signature, count in [("params: &Parameters<F, E>,", 1), (" + Serialize", 2),
                                 ("final_cube(", 2), ("ntt_forward_ext::<F, E>", 1)]:
            if fast.count(signature) != count:
                raise RuntimeError("unexpected sparse verifier dispatch")
        return ("""pub struct Error;
pub struct Parameters {width: usize, lane_vars: usize, zk_blinding: bool}
pub trait External<E> {
    fn final_cube(&self, pt:&[E], prefix:&[E], n:usize) -> Result<Vec<E>, Error>;
    fn ntt_forward_ext(&self, size:usize, buf:&mut [E]) -> Result<(), Error>;
    fn fallback(&self) -> Result<Vec<E>,Error>;
}
"""
                + fast.replace("params: &Parameters<F, E>,",
                               "params: &Parameters, service: &impl External<E>,")
                      .replace(" + Serialize", "")
                      .replace("final_cube(", "service.final_cube(")
                      .replace("ntt_forward_ext::<F, E>", "service.ntt_forward_ext")
                + "    service.fallback()\n}\n")

    def registration():
        src = read("pcs/src/matrix_weighted/whir/deferred.rs")
        matrix = read("algebra/src/matrix_weighted.rs")
        term = re.compile(r'Error\(\s*"[^"]*",?\s*\)')
        # Error text never affects acceptance. Specialize trait bounds to
        # the Goldilocks base operations used by these bodies. The general
        # evaluator is an arbitrary callback, proved unreachable below.
        def base(text):
            return term.sub("Error", text).replace("pub(super)", "pub").replace("F: Field", "F: Base").replace("F: PrimeField", "F: Base")
        claim = item(src, "fn physical_claim<")
        other = ('PackedTable::evaluate_slice(high, width, &full, query)\n'
                 '            .map_err(|_| Error("deferred lift top evaluation"))?')
        if claim.count(other) != 1:
            raise RuntimeError("Review the generic evaluation fallback")
        claim = claim.replace(other, "F::other(high, width, &full, query)?")
        return (
            "pub trait Base: PrimeField + Add<Output=Self> + Mul<Output=Self> + PartialEq {\n"
            "    fn zero() -> Self;\n    fn canonicalized(self) -> Self;\n"
            "    fn other(h:usize,w:usize,a:&[Self],q:&[MatrixPair<Self>]) -> Result<Vec<Self>,Error>;\n}\n"
            + base(item(matrix, "pub fn canonical_entries<"))
            + item(whir, "pub(crate) fn lift_read<")
            + item(whir, "fn lift_write<") + item(whir, "fn lift_expand<")
            + "impl LiftRowLayout {\n" + base(method(whir, "pub fn expand_row_evals<")) + "}\n"
            + base(item(src, "fn selected_values<") + item(src, "fn registered_stage<")
                   + item(src, "pub(super) fn registered_values<"))
            + base("".join(item(src, "fn " + n + "<") for n in
                           ["top_component", "top_layer", "top_three", "agrees"])
                   + claim + item(src, "fn physical_column<") + item(src, "fn physical_stage<")
                   + item(src, "pub(super) fn physical_rows<"))
        )

    def preflight():
        matrix = read("algebra/src/matrix_weighted.rs")
        term = re.compile(r'Error\(\s*"[^"]*",?\s*\)')
        # The only parameters read by these closures are the word size
        # and logical variable count. Keep both opaque until the call site.
        def generic(name):
            fun = method(dispatch, "fn " + name + "(")
            return term.sub("Error", fun.replace("fn " + name + "(", "pub fn " + name + "<F: Base>("))
        verifier = method(dispatch, "fn verify_deferred_multi_root_inner<")
        positions = one(verifier, r"^        let queried_pos = map_queries\(stages,.*?^        \}\)\?;")
        return (
            "impl<F: Base> Matrix<F> {\n"
            + method(matrix, "fn has_shape(") + method(matrix, "fn canonical_copy(") + "}\n"
            + "impl<F: Base> MatrixPair<F> {\n" + method(matrix, "pub fn canonical_pair(") + "}\n"
            + item(dispatch, "fn map_queries<")
            + item(dispatch, "fn stage_positions(")
            + "pub struct QueryParams { pub width: usize, pub logical_vars: usize }\n"
            + "impl QueryParams {\n" + generic("canonical_queries") + generic("canonical_stage_queries") + "}\n"
            + "pub fn positions<F: Base>(stages:&[DeferredStageClaim<F>], num_tables:usize)"
              " -> Result<Vec<Vec<Option<usize>>>,Error> {\n"
            + term.sub("Error", positions) + "    Ok(queried_pos)\n}\n"
            + item(whir, "pub(crate) enum LiftMapIssue")
            + item(whir, "fn mark_lift_rows(") + item(whir, "fn all_lift_rows_seen(")
            + item(whir, "fn lift_map_issue(") + item(whir, "pub(crate) fn lift_maps_issue(")
            + "".join(item(dispatch, name) for name in [
                "fn lift_stage_fits(", "fn lift_stages_fit<", "fn lift_row_total(", "fn dense_row_total(",
                "enum LiftLayoutError", "fn logical_rows_fit(", "fn check_lift_layouts<",
                "fn admit_lift_layouts<",
            ])
        )

    def direct_assembly(stage):
        # Expand the three role-specific aliases. Keep the error variants.
        # The callers only convert ClaimError to a role-specific diagnostic.
        # Passing any result of the optional last stage overapproximates
        # non-lifted executions without changing the earlier stage vector.
        def replace_once(body, old, new):
            if body.count(old) != 1:
                raise RuntimeError("review direct half-equality stage")
            return body.replace(old, new)

        definitions = (
            "type Products<F> = (Vec<Vec<MatrixPair<F>>>, Vec<Vec<Vec<F>>>);\n"
            "type Lookups<F> = (Vec<usize>, Vec<Vec<MatrixPair<F>>>, Vec<Vec<Vec<F>>>);\n"
            "type Acc<F> = (Products<F>, Products<F>, Vec<MatrixPair<F>>);\n"
            "type Mono<F> = (Products<F>, Products<F>, Products<F>);\n"
        )
        functions = item(stage, "pub(crate) enum ClaimError") + "".join(
            item(stage, name + "<") for name in (
                "pub(crate) fn block_claim", "fn factors", "pub(crate) fn direct_stages",
                "pub(crate) fn individual")) + item(stage, "fn direct_indices(")
        issue = item(read("snarks/src/packed_relation.rs"), "pub(crate) fn single_claim<")
        functions += (replace_once(issue, "    use crate::virtual_schedule::singleton;", "")
                      .replace("DeferredClaims<F>", "Products<F>"))
        # Retain the value vector of each extraction. Its zero proof and
        # witness are opaque parameters here. The helper only reads value.
        extraction = item(key_stage, "pub struct Extraction<")
        extraction = replace_once(extraction, "<F, S>", "<F, X, S>")
        functions += replace_once(extraction, "ZeroProof<F>", "X")
        functions += item(key_stage, "fn query_values<")
        for name in ("key_inputs", "key_outputs"):
            helper = item(key_stage, "fn " + name + "<")
            helper = re.sub(r"^    use crate::virtual_schedule::\{[^}]*\};\n", "", helper, flags=re.M)
            functions += (helper.replace("NTTField, S", "NTTField, X, S")
                          .replace("Extraction<F, S>", "Extraction<F, X, S>")
                          .replace("NTTField", "PrimeField"))
        # Only the lifted layout enters the rotation-tail theorem. On the
        # other path allow any result after the first optional stage.
        tail = item(canonical, "fn rotation_tail<")
        tail = replace_once(tail, "    use crate::virtual_schedule::block_claim;", "")
        tail = replace_once(tail, "    width: usize,",
                            "    width: usize, extra: Result<Vec<DeferredStageClaim<F>>, ClaimError>,")
        tail = replace_once(tail, """            let mut extra = virtual_half_stage(d, width, acc_base_q)?;
            extra.table_indices = (base..base + 2 * d).collect();
            stages.push(extra);""", "            return extra;")
        functions += tail.replace("NTTField", "PrimeField").replace(">, Error>", ">, ClaimError>")
        # The last four V17 stage records take the very same returned
        # queries and coefficient rows as the prefix terminal checks.
        pbs = read("snarks/src/packed_pbs/canonical/prefix_checks.rs")
        functions += "pub mod prefix_checks {\nuse super::*;\n"
        functions += item(canonical, "fn remap_role0_prefix_batch_witness(")
        for declaration in ("fn stage<", "fn digit_stage<", "pub(super) fn stages<"):
            functions += item(pbs, declaration).replace("DeferredClaims<F>", "Products<F>").replace(
                "pub(super)", "pub")
        functions += "}\n"
        for role, src in (("0", canonical), ("2", key_stage)):
            build = item(src, "fn build_role" + role + "_virtual_stage_claims<")
            build = re.sub(r"^    use crate::virtual_schedule::\{[^}]*\};\n", "", build, flags=re.M)
            build, edits = re.subn(
                r'\n    \.map_err\(\|e\| match e \{\s*ClaimError::Factors => error\("[^"]*"\),'
                r'\s*ClaimError::Source => error\("[^"]*"\),\s*\}\)', "", build)
            if edits != 1:
                raise RuntimeError("review direct builder diagnostics")
            if role == "0":
                build = replace_once(build, "    width: usize,",
                                     "    width: usize, extra: Result<DeferredStageClaim<F>, ClaimError>,")
                build = replace_once(build, "virtual_half_stage(d, width, acc_base_q)?", "extra?")
            functions += build.replace(">, Error>", ">, ClaimError>").replace("F: NTTField", "F: PrimeField")
        return (definitions + functions
                .replace("crate::packed_extension_lookup::canonical::gkr::DeferredClaims<F>", "Lookups<F>")
                .replace("crate::packed_relation::DeferredClaims<F>", "Products<F>")
                .replace("packed_relation::DeferredClaims<F>", "Products<F>")
                .replace("relation::DeferredClaims<F>", "Products<F>")
                .replace("acc::VirtualCmuxDeferredClaims<F>", "Acc<F>")
                .replace("mono::canonical::VirtualCmuxMonoClaims<F>", "Mono<F>")
                .replace("algebra::matrix_weighted::MatrixPair", "MatrixPair"))

    def root_lists(stage):
        # Project shared references to copied digests. No helper compares
        # addresses or writes through these references. The public key
        # parameters travel with the oracle and are never inspected here.
        oracle = item(read("snarks/src/packed_oracle.rs"),
                      "pub struct CanonicalVerifierOracle<")
        if re.findall(r"^    pub (.*),$", oracle, re.M) != [
                "parameters: &'a P", "commitment: &'a Commitment<O>"]:
            raise RuntimeError("review public key oracle projection")
        fields = oracle.replace("'a, ", "").replace("&'a ", "").replace("Commitment<O>", "O")
        columns = item(read("snarks/src/packed_oracle.rs"), "pub(crate) fn key_columns<")
        if columns.count("commitment: &roots[i]") != 1:
            raise RuntimeError("review public column projection")
        # Copy the immutable parameter reference as a value. The loop
        # neither compares the references nor writes through them.
        fields += (columns.replace("<'a, D, P>(", "<D: Copy, P: Copy>(")
                   .replace("parameters: &'a P", "parameters: P")
                   .replace("&'a [Commitment<D>]", "&[D]")
                   .replace("CanonicalVerifierOracle<'a, D, P>", "CanonicalVerifierOracle<D, P>")
                   .replace("commitment: &roots[i]", "commitment: roots[i]"))
        roots = "".join(item(stage, s + "<") for s in [
            "fn append_roots", "fn append_keys", "pub(crate) fn direct_roots", "pub(crate) fn batch_roots",
            "fn collect_batch"
        ])
        for term in ["roots.push(&group[i]);", "roots.push(keys[i].commitment);", "roots.push(&inputs[g]);"]:
            if roots.count(term) != 1:
                raise RuntimeError("review root copy " + term)
        return fields + (roots.replace("roots.push(&", "roots.push(")
                         .replace("&'a Commitment<D>", "D")
                         .replace("&'a [", "&[")
                         .replace("Commitment<D>", "D")
                         .replace("CanonicalVerifierOracle<'a, D, P>", "CanonicalVerifierOracle<D, P>")
                         .replace("<'a, D", "<D: Copy"))

    def virtual_schedule():
        stage = read("snarks/src/virtual_schedule.rs")
        # Immutable root references have the same projection as commitments().
        # Preserve shared aliases and both lifetimes as read-only slice values.
        checked = stage[stage.index("type Check ="):]
        if checked.count("&[&Commitment<D>]") != 4 or checked.count("&'a [&'a Commitment<D>]") != 2:
            raise RuntimeError("Review the schedule commitment projections")
        assembly = "".join(item(stage, name + "<") for name in (
            "fn with_tail", "fn rectangular", "fn coefficient_rows", "pub(crate) fn singleton",
            "fn lookup_rows",
            "fn key_rows", "pub(crate) fn assemble"))
        return (checked + assembly + direct_assembly(stage) + root_lists(stage)).replace("&[&Commitment<D>]", "&[Commitment<D>]").replace(
            "&'a [&'a Commitment<D>]", "&'a [Commitment<D>]"
        ).replace("pub(crate)", "pub")

    def projections():
        deferred = read("pcs/src/matrix_weighted/whir/deferred.rs")
        batch = read("pcs/src/matrix_weighted/whir/batchfold.rs")
        # Aeneas does not lower nested shared references in a loop.
        # The input projection dereferences the immutable commitments.
        # Every iteration reads one Copy digest, in the same slice order.
        roots = item(deferred, "pub(super) fn commitments<")
        if roots.count("&[&Commitment<D>]") != 1 or roots.count("roots[i].root") != 1:
            raise RuntimeError("Review shared commitment references")
        roots = roots.replace("&[&Commitment<D>]", "&[Commitment<D>]")
        heights = item(batch, "fn verify_opening_sizes<")
        if heights.count('Error("BatchFold proof dimensions")') != 1:
            raise RuntimeError("Review per-table dimension check")
        return (
            item(read("pcs/src/matrix_weighted.rs"), "pub struct Commitment<")
            + "pub mod whir {\n" + item(whir, "pub struct Commitment<") + "}\n"
            + roots.replace("pub(super)", "pub")
            + heights.replace('Error("BatchFold proof dimensions")', 'Error')
        )

    def support():
        batch = read("pcs/src/matrix_weighted/whir/batchfold.rs")
        backend = read("pcs/src/matrix_weighted/backend.rs")
        matrix = read("algebra/src/matrix_weighted.rs")
        return (
            "use core::ops::{Add, Mul, Sub, AddAssign, MulAssign};\n"
            "pub trait Field: Copy + Add<Output=Self> + Mul<Output=Self> + AddAssign + MulAssign {\n"
            "    fn zero() -> Self;\n    fn one() -> Self;\n}\n"
            "pub trait PrimeField: Copy {}\npub trait NTTField: PrimeField {}\n"
            "pub trait AbstractExtensionField<F>: Field + Sub<Output=Self> + Mul<F, Output=Self> + Add<Output=Self> + Mul<Output=Self> + AddAssign + MulAssign { fn from_base(x: F) -> Self; }\n"
            + "#[derive(Clone)]\n" + item(matrix, "pub struct Matrix<F>")
            + "#[derive(Clone)]\n" + item(matrix, "pub struct MatrixPair<F>")
            + "impl<F> Matrix<F> {\n" + method(matrix[matrix.index("pub struct Matrix<F>"):],
                                              "pub fn values(&self)") + "}\n"
            + item(whir, "pub struct LiftRowLayout")
            + item(backend, "pub struct DeferredStageClaim<")
            + item(batch, "struct Term<E>")
            + item(batch, "fn row_claim<")
            + item(batch, "fn sparse_support<")
            + item(batch, "fn statement<")
            + item(batch, "fn plain_statement<")
            + item(batch, "fn sparse_terminal<")
            + item(batch, "fn packed_transform(")
            + "".join(item(batch, "fn packed_" + suffix + "<") for suffix in
                     ["mode", "component", "layer", "query", "accumulate", "weight", "weights"])
            + weights_driver() + registration() + preflight() + projections() + virtual_schedule()
        )

    def transitions():
        root = "snarks/src/packed_extension_lookup/canonical/"
        mult = read(root + "mult_gkr.rs")
        checks = read(root + "mult_gkr/verifier.rs")
        gkr = read(root + "gkr.rs")
        funcs = (
            "#[derive(Clone,Copy)]\n" + item(gkr, "pub struct CubicPoly<")
            + item(gkr, "impl<EF: Field> CubicPoly<EF> {")
            + item(mult, "pub struct LayerProof<") + item(mult, "fn eq_scalar<")
            + item(checks, "pub(super) enum LayerError")
            + "".join(item(checks, "fn " + name + "<") for name in (
                "interpolate", "coordinate", "combine_values", "combine_products",
                "equality", "cubic_rounds", "transition"))
            + item(checks, "pub(super) fn begin_tree<") + item(checks, "pub(super) fn verify_layers<")
        )
        # Specialize the three Serialize arguments without changing their
        # construction or labels. Lean checks their bincode messages.
        for name, label in [("top", "top evals"), ("cubic", "sumcheck poly"), ("pairs", "child evals")]:
            funcs, count = re.subn(
                r'child\.append_message\((\s*b"Mult-GKR ' + label + ' v1")',
                r'child.' + name + r'(\1', funcs)
            if count != 1:
                raise RuntimeError("Review GKR messages " + label)
        return (
            "use core::ops::{Add,Sub,Mul};\n"
            "pub trait Field: Copy + PartialEq + Add<Output=Self> + Mul<Output=Self> + Sub<Output=Self> {\n"
            " fn zero() -> Self; fn one() -> Self;\n}\n"
            "pub trait Feedback<E: Field> { fn get_challenge(&mut self, label: &[u8]) -> E;\n"
            " fn top(&mut self, label: &[u8], data: &&[[E;2]]);\n"
            " fn pairs(&mut self, label: &[u8], data: &(u64,&Vec<[E;2]>));\n"
            " fn cubic(&mut self, label: &[u8], data: &(u64,u64,&CubicPoly<E>)); }\n"
            + funcs.replace("pub(super) ", "").replace("&mut Transcript<EF>", "&mut T")
            .replace("EF: Field + Serialize>", "EF: Field, T: Feedback<EF>>")
        )

    def scalar_matrix():
        matrix = read("algebra/src/matrix_weighted.rs")
        impl = matrix[matrix.index("pub struct Matrix<F>"):matrix.index("pub struct MatrixPair<F>")]
        ext = read("snarks/src/packed_extension.rs")
        body = (item(matrix, "pub struct Matrix<F>") + item(matrix, "pub struct MatrixPair<F>")
                + item(matrix, "pub struct BroadcastQuery<F>")
                + "impl<F: Field> Matrix<F> {\n"
                + method(impl, "fn column(")
                + "".join(method(impl, "pub fn " + f + "(") for f in ("new", "validate", "mul"))
                + "}\n" + "pub type Query<F> = BroadcastQuery<F>;\n"
                + "".join(item(ext, f) for f in (
                    "fn dimensions<", "fn from_columns<", "pub fn multiplication<",
                    "fn coefficient_pair<", "fn lane_weight<", "fn lane_columns<",
                    "fn scalar_rows<", "pub fn scalar_query<")))
        return (
            "use core::ops::{AddAssign, Mul, Sub};\n"
            "pub trait Field: Copy + AddAssign + Mul<Output=Self> {fn zero()->Self;}\n"
            "pub trait Weight:Copy+Mul<Output=Self>+Sub<Output=Self>{fn one()->Self;}\n"
            "pub trait Basis<F>:Weight+Copy+Mul<Output=Self>+Sub<Output=Self>{const D:usize;"
            "fn monomial(i:usize)->Self;fn as_base_slice(&self)->&[F];}\n"
            "pub struct ShapeError;\n"
            + re.sub(r'ShapeError\("[^"]*"\)', 'ShapeError',
                     body.replace("AbstractExtensionField<F>", "Basis<F>")
                     .replace("<EF: Field>", "<EF: Weight>"))
        )

    def tuple_draws():
        code = read("snarks/src/packed_extension_lookup.rs")
        funcs = "".join(item(code, "fn " + f + "<") for f in (
            "tuple_powers", "tuple_value", "tuple_values", "tuple_rejected", "tuple_draw"))
        config = read("snarks/src/packed_tuple_lookup.rs")
        root = "snarks/src/packed_extension_lookup/"
        mult = read(root + "canonical/mult_gkr.rs")
        checks = read(root + "canonical/mult_gkr/verifier.rs")
        funcs += (
            item(config, "pub struct Config<F> {")
            + "impl<F: PrimeField> Config<F> {\n"
            + "".join(one(config, r"^    pub fn " + name + r"\(.*?^    \}")
                      for name in ("table", "num_columns", "repetitions", "logical_len"))
            + "}\n" + item(read(root + "deferred.rs"), "pub struct Request<F> {")
            + item(checks, "pub(super) struct Coin<").replace("pub(super) ", "pub ")
            + item(mult, "fn pow_ef<") + item(checks, "fn product<")
            + item(checks, "pub(super) fn correct_total(").replace("pub(super) ", "")
            + item(checks, "pub(super) fn correct_totals<").replace("pub(super) ", "")
            + item(checks, "fn repeated_products<")
            .replace(" + Serialize>", ", T: Feedback<EF>>")
            + item(checks, "pub(super) fn top_products<").replace("pub(super) ", "")
            .replace(" + Serialize>", ", T: Feedback<EF> + Post>")
        )
        # Only the order-preserving copies of the two shared references
        # enter this kernel. Each bind callback is the corresponding
        # successful invocation on the same concrete release trace.
        oracles = item(read("snarks/src/packed_oracle.rs"), "pub struct CanonicalVerifierOracle")
        oracles = (re.sub(r"(?m)^\s*///.*$", "", oracles)
                   .replace("<'a, O, P>", "<O, P>").replace("&'a ", "").replace("Commitment<O>", "O"))
        select = (item(mult, "fn ordinal_sources<")
                  .replace("fn ordinal_sources<'a, O, P>", "fn ordinal_sources<O: Copy, P: Copy>")
                  .replace("<'a, O, P>", "<O, P>"))
        issue = item(mult, "fn issue_requests<")
        issue = re.sub(
            r"fn issue_requests<F, EF, H, P>.*?\n\{",
            "fn issue_requests<F: PrimeField, O: Copy, P: Copy, T: Issue<F,O,P>>("
            "parent: &mut T,helper: &P, sources: &[CanonicalVerifierOracle<O,P>],"
            "requests: &[Request<F>]) -> Result<(usize, usize, usize), Error> {", issue, count=1, flags=re.S)
        issue = (issue.replace("bind::<F, EF, H, P>(parent, ", "parent.bind(")
                 .replace('error("mult-gkr lookup geometry")', "Error")
                 .replace('error("mult-gkr lookup repetitions overflow")', "Error"))
        collect = item(read("snarks/src/packed_oracle.rs"), "pub(crate) fn oracle_contexts")
        collect = ("pub trait HasContext<O> { fn context(&self) -> Result<O,Error>; }\n"
                   "fn oracle_contexts<O:Copy,P:HasContext<O>>(sources: &[CanonicalVerifierOracle<O,P>])"
                   " -> Result<Vec<(O,O)>,Error> " + collect[collect.index("{"):])
        params = item(read("snarks/src/packed_oracle.rs"), "pub(crate) fn parameter_contexts")
        collect += ("fn parameter_contexts<O:Copy, P:HasContext<O>>(parameters: &[P])"
                    " -> Result<Vec<O>,Error> " + params[params.index("{"):])
        funcs += (oracles + "\npub struct Error;\n"
                  "pub trait Issue<F,O,P> { fn bind(&mut self, config:&Config<F>, helper:&P,"
                  " local:&[CanonicalVerifierOracle<O,P>])->Result<(usize,usize),Error>; }\n"
                  + select + issue + collect)
        # Normalize through the identity WHIR and stacked accessors. A
        # nonmutating validator returning unit contributes no data on
        # success. Keep the actual constructor and both collection loops.
        views = read(root + "canonical.rs")
        new_config = one(config, r"^    pub fn new\(logical_len: usize, table:.*?^    \}")
        validation = one(config, r"^    fn validate\(&self\) -> Result<\(\), Error> \{.*?^    \}")
        check = validation[:validation.index("{")] + "{ Ok(()) }\n"
        functions = (item(views, "fn canonical_config<") + item(mult, "fn canonical_requests<"))
        bounds = "where\n    F: PrimeField,\n    H: Hash + Send + Sync,\n    P: CanonicalPcs<F, H>,"
        if functions.count(bounds) != 2 or functions.count(".map_err(convert)") != 1:
            raise RuntimeError("review lookup normalization adapters")
        funcs += ("pub trait Pcs<F>{fn normalize_values(&self, row:Vec<F>)->Vec<F>;}\n"
                  "impl<F:PrimeField> Config<F>{\n" + new_config + check + "}\n"
                  + functions.replace(bounds, "").replace("<F, H, P>(", "<F, P>(")
                  .replace("config<F, P>(", "config<F:PrimeField, P:Pcs<F>>(")
                  .replace("requests<F, P>(", "requests<F:PrimeField, P:Pcs<F>>(")
                  .replace(".map_err(convert)", ""))
        # The terminal reads the exact returned tickets and the final vector
        # of layer claims. Separate the base and extension operations for the
        # projection, so their two zero elements cannot be interchanged.
        algebra = read("algebra/src/extension/binomial_extension.rs")
        bridge = read("snarks/src/packed_extension.rs")
        gkr = read(root + "canonical/gkr.rs")
        terminal = (item(gkr, "pub struct VirtualLinear<")
                    + item(bridge, "fn dimensions<") + item(bridge, "pub fn element<")
                    + item(checks, "pub(super) fn project_sources<")
                    + item(checks, "fn direct_value<") + item(checks, "fn affine_value<")
                    + item(checks, "fn leaf_value<") + item(checks, "pub(super) fn terminal<"))
        funcs += ("pub trait Datum: Copy+PartialEq {fn zero() -> Self;}\n"
                  "pub trait Letters<F> {const D:usize; fn from_base(b:F)->Self;"
                  "fn from_base_slice(bs:&[F])->Self;}\n"
                  "pub struct ShapeError;\n"
                  "pub struct BinomialExtensionField<F,const D:usize>{value:[F;D]}\n"
                  + item(algebra, "fn copy_extension<")
                  + terminal.replace("pub(super) ", "").replace("bridge::", "")
                  .replace("AbstractExtensionField<F>", "Field + Letters<F>")
                  .replace("<F: Field", "<F: Datum")
                  .replace('ShapeError("extension/packing dimension")', 'ShapeError')
                  .replace('ShapeError("extension projection/padding")', 'ShapeError'))
        # Keep the post-matrix fallback abstract. The concrete scalar
        # query proof rules out this branch at both submitted dimensions.
        project = item(checks, "pub(super) fn project_terminal<")
        project = (project.replace("pub(super) ", "")
                   .replace("F: Field, EF: AbstractExtensionField<F>",
                            "F: Datum, EF: Field + Letters<F>, A: Apply<F,EF>")
                   .replace("bridge::Query<F>", "Query<A>")
                   .replace("pulled.apply(", "pulled.extra.apply("))
        # On Some the verifier is free to return any result. Check the
        # exact submitted None branch, including its argument order.
        project = (project[:project.index("    } else {")]
                   + "    } else { pulled.extra.apply(values,width) }\n}\n")
        funcs += ("pub trait Apply<F,E> {fn apply(&self,x:&[Vec<F>],k:usize)->Result<Vec<E>,ShapeError>;}\n"
                  "pub struct Query<A> {post_matrix:Option<()>, extra:A}\n" + project)
        # Preserve both tail loops. Hash contexts and matrix pairs enter
        # as typed parameters. WHIR normalize_claim is the identity.
        find = (item(mult, "fn source_representative<")
                .replace("<'_, O, P>", "<O, P>").replace(".commitment.root", ".commitment"))
        aliases = item(mult, "fn unique_used_sources<")
        aliases = ("fn unique_used_sources<F: Datum, O: Copy+PartialEq, P: HasContext<O>>("
                   "sources:&[CanonicalVerifierOracle<O,P>],used:&[bool],values:&[Vec<F>])"
                   "->Result<Vec<usize>, Error> " + aliases[aliases.index("{"):])
        aliases = (aliases.replace("H::Output", "O").replace(".map_err(convert)?", "?")
                   .replace(".commitment.root", ".commitment"))
        aliases = re.sub(r'error\(\s*".*?"\s*,?\s*\)', "Error", aliases, flags=re.S)
        claims = item(mult, "fn selected_claims<")
        claims = ("fn selected_claims<F: Datum, Q: Clone, P: Normalize<F,Q>>("
                  "pp:&P,reps:Vec<usize>,query:&[Q],values:&[Vec<F>])"
                  "->Result<(Vec<usize>,Vec<Vec<Q>>,Vec<Vec<Vec<F>>>),Error> "
                  + claims[claims.index("{"):].replace(".map_err(convert)?", "?")
                  .replace('error("mult-gkr lookup has no used sources")', 'Error'))
        funcs += ("pub trait Normalize<F,Q> { fn normalize_claim(&self, q:Vec<Q>, v:Vec<F>)"
                  "->Result<(Vec<Q>,Vec<F>),Error>; }\n"
                  + item(mult,"fn used_slots<").replace("F: Field", "F: Datum")
                  + find + item(mult, "fn consistent_source<").replace("F: Field", "F: Datum")
                  + aliases + claims)
        rules = read("snarks/src/packed_decomposition/canonical/gkr/registry.rs")
        generator = rules[rules.index("type Jobs<F>"):rules.index("fn append_digits<")]
        if generator.count(".clone()") != 3 or generator.count(".map_err(convert)") != 4:
            raise RuntimeError("review the comparison table adapters")
        generator = re.sub(r"configs\[(\d)\]\.clone\(\)", r"F::copy_config(&configs[\1])", generator)
        funcs += ("pub trait Preset:PrimeField+Datum {"
                  "fn word(n:usize)->Result<Self,Error>; fn one()->Self;"
                  "fn neg_one()->Self; fn copy_config(c:&Config<Self>)->Config<Self>; }\n"
                  + generator.replace("pub(super) ", "").replace("TupleConfig", "Config")
                  .replace(".map_err(convert)", "").replace("F: PrimeField", "F: Preset")
                  .replace("-F::one()", "F::neg_one()").replace("field::<F>", "F::word")
                  .replace("comparisons::", ""))
        # References into the registry are read-only. Carry their typed
        # parameters and commitments through the two ordered concatenations.
        direct = item(rules, "fn append_digits<") + item(rules, "pub(super) fn ordered_sources<")
        direct += item(rules, "pub(crate) fn digit_oracles<").replace("pub(crate) ", "")
        stacked = item(mult, "fn stacked_oracles<")
        for listing in (direct, stacked):
            funcs += (listing.replace("pub(super) ", "")
                      .replace("<'a, O, P>(", "<O: Copy, P: Copy>(")
                      .replace("<'a, O, P>", "<O, P>").replace("&'a P", "P")
                      .replace("&'a [Commitment<O>]", "&[O]")
                      .replace("commitment: &", "commitment: "))
        gates = read("snarks/src/packed_decomposition/canonical/gkr/projection.rs")
        gate_arithmetic = "".join(item(gates, fn) for fn in (
            "pub(super) fn split_point<", "fn gate_weight<", "pub(super) fn gate_eq_weights<"))
        funcs += (gate_arithmetic.replace("pub(super) ", "")
                  .replace("EF: Field>", "EF: Field + core::ops::Sub<Output=EF>>"))
        projection = item(gates, "fn projected<")
        if projection.count("query.post_matrix.is_none()") != 1:
            raise RuntimeError("check the no-post-matrix gate projection")
        projection = (projection[:projection.index("    } else {")]
                      + "    } else { query.extra.project(input,width) }\n}\n"
                      + item(gates, "fn combined_slot<") + item(gates, "pub(super) fn matches<"))
        funcs += ("pub trait Extra<F,E> {fn project(&self,x:&[F],k:usize)->Result<E,ShapeError>;}\n"
                  + projection.replace("pub(super) ", "").replace("bridge::", "")
                  .replace("F: Field, EF: AbstractExtensionField<F>",
                           "F: Datum, EF: Field + Letters<F> + core::ops::Sub<Output=EF>, A: Extra<F,EF>")
                  .replace("Query<F>", "Query<A>").replace("projected::<F, EF>", "projected::<F, EF, A>")
                  .replace("combined_slot::<F, EF>", "combined_slot::<F, EF, A>"))
        return (
            "use core::ops::{Add,Mul,MulAssign};\n"
            "pub trait PrimeField: Copy {}\n"
            "pub trait Field: Copy + PartialEq + Add<Output=Self> + Mul<Output=Self> + MulAssign<Self> {\n"
            " fn zero() -> Self; fn one() -> Self;\n}\n"
            "pub trait Feedback<E> { fn get_challenge(&mut self, label: &[u8]) -> E; }\n"
            "pub trait Post { fn append_message(&mut self, label: &[u8], i: &usize); }\n"
            + funcs.replace("AbstractExtensionField<F> + Serialize>", "AbstractExtensionField<F>, T: Feedback<EF>>")
            .replace("&mut Transcript<EF>", "&mut T")
            .replace("AbstractExtensionField<F>", "Field + Mul<F, Output=EF>")
        )

    def units():
        return (
            "use core::ops::{Add, Mul};\n"
            "pub trait Field: Copy {}\n"
            "pub trait AbstractExtensionField<F>: Copy + Add<Output=Self> + Mul<F, Output=Self> {\n"
            "    fn zero() -> Self;\n}\n"
            + item(whir, "fn unit_response<")
        )

    def progress():
        return (
            "use core::ops::{Add, Mul, Sub, Div, MulAssign};\n"
            "pub trait Field: Copy + Add<Output=Self> + Div<Output=Self> + MulAssign { fn one() -> Self; }\n"
            "pub trait AbstractExtensionField<F>: Copy + Mul<Output=Self> + Add<Output=Self> + Sub<Output=Self> {\n"
            "    fn from_base(x: F) -> Self;\n}\n"
            + item(whir, "struct ShiftConstraint<")
            + item(whir, "struct WhirState<")
            + item(whir, "fn whir_start<")
            + item(whir, "fn whir_next<")
            + item(whir, "pub fn bit_reverse_index(")
            + item(whir, "pub fn pow_u64<")
            + item(whir, "fn whir_additional<")
            + item(whir, "fn whir_shift<")
            + item(whir, "fn fold_whir_block<")
            + item(whir, "pub fn fold_block_ext<").replace(
                "    debug_assert_eq!(block.len(), 1usize << k);\n", "")
            + "pub trait Scalar: Copy + Add<Output=Self> + Mul<Output=Self> + Sub<Output=Self> + PartialEq { fn one() -> Self; fn zero() -> Self; }\n"
            + "".join(item(whir, "fn " + name + "<").replace(
                "<E: Field>", "<E: Scalar>").replace(
                "    debug_assert_eq!(state.alphas.len() - c.var_offset, c.m_i - vars);\n", "")
                for name in ["eq_term", "whir_tail_cube", "whir_power_term", "whir_contraction",
                             "whir_plain_total", "whir_lift_total"])
            + item(whir, "fn whir_final_cosets<").replace(
                "E: AbstractExtensionField<F>", "E: AbstractExtensionField<F> + Scalar")
            + "pub struct Error;\n"
            + item(read("pcs/src/matrix_weighted/whir/batchfold.rs"), "fn final_cube<")
            .replace("<E: Field>", "<E: Scalar>")
            .replace('Error("BatchFold final cube dimension")', "Error")
        )

    def row_draws():
        src = item(whir, "fn draw_whir_rows<")
        for before, after in [
                ("fn draw_whir_rows<E: Field>(", "fn draw_whir_rows<E, T: Feedback<E>>("),
                ("&mut Transcript<E>", "&mut T")]:
            if src.count(before) != 1:
                raise RuntimeError("unexpected WHIR row sampler interface")
            src = src.replace(before, after)
        return (
            "pub trait Feedback<E> {\n"
            "    fn get_challenge(&mut self, label: &[u8]) -> E;\n"
            "}\n" + src
        )

    def positions():
        args = item(whir, "fn sample_indices<")
        # Translate the release path. The mutable slice is an output of
        # the feedback call and must be the same size as its input.
        for before, after in [
                ("fn sample_indices<E: Field>(", "fn sample_indices<T: Feedback>("),
                ("&mut Transcript<E>", "&mut T"),
                ("    debug_assert!(domain_blocks.is_power_of_two());\n", "")]:
            if args.count(before) != 1:
                raise RuntimeError("unexpected WHIR byte sampler interface")
            args = args.replace(before, after)
        return (
            "pub trait Feedback {\n"
            "    fn get_challenge_bytes(&mut self, label: &[u8], bytes: &mut [u8]);\n"
            "}\n" + args
        )

    def sparse():
        batch = read("pcs/src/matrix_weighted/whir/batchfold.rs")
        funcs = item(batch, "fn challenge<") + item(batch, "fn verify_point<")
        # Both functions take the same transcript. Expose precisely the
        # two methods used at this concrete serialized message type.
        for before, after in [("<E: Field + Serialize>", "<E: Field, T: Feedback<E>>"),
                              ("&mut Transcript<E>", "&mut T")]:
            if funcs.count(before) != 2:
                raise RuntimeError("unexpected sparse sumcheck interface")
            funcs = funcs.replace(before, after)
        return (
            "use core::ops::{Add, Mul, Sub};\n"
            "pub trait Field: Copy + Add<Output=Self> + Mul<Output=Self> + Sub<Output=Self> {}\n"
            "pub trait Feedback<E> {\n"
            "    fn append_message(&mut self, label: &[u8], msg: &(u64, [E; 2]));\n"
            "    fn get_challenge(&mut self, label: &[u8]) -> E;\n"
            "}\n"
            "mod whir {\nuse super::*;\n"
            + item(whir, "pub struct SumcheckPoly<E> {")
            + item(whir, "impl<E: Field> SumcheckPoly<E> {")
            + item(whir, "pub fn projective_sumcheck_poly<")
            + "}\n" + funcs
        )

    def sumcheck():
        poly = item(whir, "pub struct SumcheckPoly<E> {")
        method = item(whir, "impl<E: Field> SumcheckPoly<E> {")
        rounds = item(whir, "fn verify_sumcheck_rounds<")
        sig = "fn verify_sumcheck_rounds<E: Field + Serialize>(\n    transcript: &mut Transcript<E>,"
        if not rounds.startswith(sig):
            raise RuntimeError("unexpected sumcheck interface")
        # Preserve the two early exits. Only the diagnostic strings are
        # erased because this backend cannot handle a returned &'static str.
        for msg, variant in [("unexpected sumcheck round count", "Count"),
                             ("sumcheck round check failed", "Sum")]:
            old = f'Error("{msg}")'
            if rounds.count(old) != 1:
                raise RuntimeError("unexpected sumcheck error path")
            rounds = rounds.replace(old, "Error::" + variant)
        return (
            "use core::ops::{Add, Mul};\n"
            "pub trait Field: Copy + PartialEq + Add<Output=Self> + Mul<Output=Self> {}\n"
            "pub enum Error { Count, Sum }\n"
            "pub trait Feedback<E> {\n"
            "    fn append_message(&mut self, label: &[u8], msg: &(u64, u64, &SumcheckPoly<E>));\n"
            "    fn get_challenge(&mut self, label: &[u8]) -> E;\n"
            "}\n"
            + poly + method
            + rounds.replace(sig, "fn verify_sumcheck_rounds<E: Field, T: Feedback<E>>(\n"
                             "    transcript: &mut T,")
        )

    return {
        "sampler": (item(sampler, "pub(crate) struct CanonicalSampler {")
                    + item(sampler, "impl CanonicalSampler {")),
        "stream": xof,
        "hooks": hooks(),
        "sponges": sponges(),
        "preparation": preparation(),
        "monomials": basis_builder(),
        "callbacks": callback_bodies(),
        "wireint": wire_format(rust),
        "digestbytes": digest_bytes(),
        "sexticbytes": sextic_bytes(),
        "keydata": key_data(),
        "inventory": inventory(),
        "profile": (
            item(profile, "pub enum Backend {") + item(profile, "pub struct Role {")
            + item(profile, "pub struct Specification {") + item(profile, "pub struct ClassicalProfile {")
            + item(profile, "pub struct ProfileParameters<P> {")
            + item(profile, "impl<P> ProfileParameters<P> {")
            + "mod final_stage {\n" + item(key_stage, "pub struct Parameters<'a, P> {") + "}\n"
            + item(canonical, "pub struct Parameters<'a, P> {")
            + "mod classical {\nuse super::*;\n"
            + item(classical, "pub(super) fn parameters<P>") + "}\n"
            + one(canonical, r"^pub const PROTOCOL_VERSION_GKR_VIRTUAL: u32 = \d+;$")
            + one(canonical, r"^pub const PROTOCOL_VERSION_GKR_PREFIX: u32 = \d+;$")
        ),
        "group": (item(decomposition, "fn count_digits(") +
                  item(read("pcs/src/matrix_weighted/whir.rs"), "fn witness_group<") +
                  "\n" + item(read("snarks/src/packed_decomposition/canonical/gkr.rs"),
                              "fn virtual_borrow_count(") + group_selection()),
        "wiring": (
            item(classical, "pub enum WireRef {") + item(classical, "pub struct WiredProgram<F> {")
            + item(pbs, "pub struct Statement<'a, F> {") + "\n"
            + one(wiring, r"^pub\(crate\) enum WireError \{.*?^pub\(crate\) fn "
                          r"validate_and_resolve_wired_statements<.*?^\}")
            + "mod modulus {\n    mod goldilocks {\n"
            + one(modulus, r"^pub const P: u64 = [^;]+;$")
            + "    }\n    pub use self::goldilocks::P as GOLDILOCKS_P;\n}\n"
            + "#[derive(Clone, Copy)]\n" + one(gold, r"^pub struct Goldilocks\(u64\);$")
            + item(gold, "impl Goldilocks {") + item(gold, "impl PartialEq for Goldilocks {")
            + item(pbs, "pub struct Config {")
            + item(canonical, "pub struct GeneralPbsStatement<F> {")
            + projected_outputs()
            + item(nand, "pub(crate) fn add_masks<") + item(nand, "pub(crate) fn nand_gate<")
            + item(nand, "pub(crate) fn nand_statements<")
            + "use std::ops::{Add, Neg};\n" + item(gold, "impl Add<Self> for Goldilocks {")
            + item(traits, "pub trait AddReduce<") + one(modulus, r"^const EPSILON: u64 = [^;]+;$")
            + one(modulus, r"^pub struct GoldilocksModulus;$")
            + item(reductions, "impl AddReduce<GoldilocksModulus> for u64 {")
            + "use modulus::GOLDILOCKS_P as P;\n" + item(modulus, "pub fn to_canonical_u64(")
            + item(gold, "impl Neg for Goldilocks {") + item(traits, "pub trait NegReduce<")
            + "mod ops {\nuse super::*;\n"
            + item(reductions, "impl NegReduce<GoldilocksModulus> for u64 {") + "}\n"
            # Only the supertraits and associated items reached by the LUT.
            + "pub trait PrimeField: Copy + Neg<Output=Self> + Add<Self,Output=Self> {\n"
            + "    type Value: std::ops::Shr<u32,Output=Self::Value>;\n"
            + "    const MODULUS_VALUE: Self::Value;\n"
            + "    fn new(value: Self::Value) -> Self;\n}\n"
            + "impl PrimeField for Goldilocks {\n"
            + one(field, r"^    type Value = u64;$")
            + one(field, r"^    const MODULUS_VALUE: Self::Value = [^;]+;$")
            + one(field, r"^    fn new\(value: Self::Value\).*?^    \}") + "}\n"
            + item(monomial, "fn dense_nand_lut<") + public_frontend() + public_sizes()
        ),
        "branches": branches(),
        "nodes": nodes(),
        "stacklog": stack_log(),
        "transforms": (
            "use core::ops::{Add, Sub, Mul};\npub trait Field: Copy + Add<Output=Self> + Sub<Output=Self> + Mul<Output=Self> {}\n\n"
            + item(public_key, "fn coefficients<")
            + item(public_key, "fn transform<")
            + item(public_key, "fn encode<")
            + item(public_key, "fn powers<")
            + item(public_key, "fn key_row<") + item(public_key, "fn codewords<")
            + one(public_key, r"^type Stamp = .*?;$")
            + item(public_key, "fn leaf<") + item(public_key, "fn parent<")
            + item(public_key, "fn bind_root<") + item(public_key, "fn subtree<")
            + item(public_key, "fn slots<") + item(public_key, "fn group<")
            + item(public_key, "fn key_roots<")
            + item(public_key, "fn expansion(") + item(public_key, "enum Parameter")
            + item(public_key, "fn provision<")
        ),
        "curves": interpolation(),
        "positions": positions(),
        "rowdraws": row_draws(),
        "claims": claims(),
        "progress": progress(),
        "units": units(),
        "dense": scalar_matrix(),
        "tuples": tuple_draws(),
        "transitions": transitions(),
        "coordinates": forward_coordinates(),
        "support": support(),
        "squaring": item(whir, "fn whir_square_n<"),
        "ranking": sortable(),
        "binding": table_roots(),
        "tablescan": table_checks(),
        "heights": "pub struct Error;\n" + re.sub(
            r'Error\("[^"]+"\)', "Error", item(whir, "fn lift_row_layout<")),
        "packing": "pub struct Error;\n" + re.sub(r'Error\("[^"]+"\)', "Error",
            "\n\n".join(item(whir, start) for start in (
                "fn reserve_lift_slots(", "fn lift_group_index<", "fn insert_lift_table<",
                "pub(crate) fn resolve_lift_groups<"))),
        "leaf": leaf(),
        "fixed": fixed(),
        "radices": radices(),
        "comparison": comparisons(),
        "opening": opening(),
        "quadratic": sumcheck(),
        "sparse": sparse(),
        "visit": item(whir, "fn visit_whir_rounds<"),
        "wide": (
            "mod modulus {\n    mod goldilocks {\n"
            + one(modulus, r"^pub const P: u64 = [^;]+;$")
            + "    }\n    pub use self::goldilocks::P as GOLDILOCKS_P;\n"
              "    pub(crate) use super::reduce160;\n}\n"
            + "#[derive(Clone, Copy)]\n" + one(gold, r"^pub struct Goldilocks\(u64\);$")
            + item(gold, "impl Goldilocks {") + item(gold, "impl PartialEq for Goldilocks {")
            + "pub trait Field { type Value; fn new(value: Self::Value) -> Self; }\n"
            + "impl Field for Goldilocks {\n"
            + one(field, r"^    type Value = u64;$")
            + one(field, r"^    fn new\(value: Self::Value\).*?^    \}") + "}\n"
            + "use std::ops::Add;\n" + item(gold, "impl Add<Self> for Goldilocks {")
            + item(traits, "pub trait AddReduce<") + one(modulus, r"^const EPSILON: u64 = [^;]+;$")
            + one(modulus, r"^pub struct GoldilocksModulus;$")
            + item(reductions, "impl AddReduce<GoldilocksModulus> for u64 {")
            + word_arithmetic() + division() + coordinates()
        ),
    }


def generate(out, name, source, flags=()):
    rs = out / f"{name}.rs"
    rs.write_text(source)
    ir = rs.with_suffix(".llbc")
    run([TOOLS / "charon", "rustc", "--sysroot", "default", "--preset=aeneas",
         "--include", "core::ops::bit", *flags,
         "--dest-file", ir, "--", "--crate-type=lib", "--edition=2024",
         "--crate-name", name, *(["-C", "overflow-checks=off"] if name in {"stream","wide","monomials","callbacks","radices"} else []), rs], out / f"{name}.charon.log")
    if json.loads(ir.read_text()).get("has_errors") is not False:
        raise RuntimeError(f"incomplete {name} extraction")
    run([TOOLS / "aeneas", "-backend", "lean", "-dest", out, "-abort-on-error", "-all-computable", ir],
        out / f"{name}.aeneas.log")
    return (out / (name.capitalize() + ".lean")).read_text()


def translate(out, name, source):
    if name == "sampler":
        lean = generate(out, name, source, ["--include", "core::num::_::div_ceil",
                                           "--include", "core::ops::range"])
        # The generated call unpacks ((), updated reader, updated slice).
        # The backend's stock FnMut type forgets the mutable slice result.
        # Supply that dictionary type and aliases for the sysroot operations.
        # Do not change the generated RHS of any function.
        old = "core.ops.function.FnMut T0 (Slice Std.U8) Unit"
        pattern = ("let (_, read1, s1) ←\n"
                   "    coreopsfunctionFnMutT0TupleMutSliceU8TupleInst.call_mut read s")
        if lean.count(old) != 3 or lean.count(pattern) != 1 or lean.count("namespace sampler\n") != 1:
            raise RuntimeError("unexpected mutable callback interface")
        lean = lean.replace(old, "MutSliceFnMut T0 (Slice Std.U8) Unit")
        lean = lean.replace("namespace sampler\n", """abbrev Aeneas.Std.U32.div (x y : U32) := x / y
abbrev Aeneas.Std.U32.rem (x y : U32) := x % y

namespace sampler

structure MutSliceFnOnce (State Arg Ret : Type) where
  call_once : State → Arg → Result (Ret × Arg)

structure MutSliceFnMut (State Arg Ret : Type) where
  FnOnceInst : MutSliceFnOnce State Arg Ret
  call_mut : State → Arg → Result (Ret × State × Arg)
""")
    elif name == "sponges":
        lean = generate(out, name, source, ["--include", "core::mem::take"])
    elif name == "monomials":
        lean = generate(out, name, source, ["--include", "core::option::_::copied"])
    elif name == "radices":
        lean = generate(out, name, source, ["--include", "core::option::_::ok_or",
            "--include", "core::option::_::and_then"])
    elif name == "hooks":
        lean = generate(out, name, source, ["--include", "core::option::_::ok_or"])
    elif name == "support":
        lean = generate(out, name, source, [
            "--include", "core::option::_::ok_or",
        ])
        # Vec has an opaque allocator in the backend. Its observable
        # length is the length of the element list. The Option comparison
        # is used only on two machine sizes.
        empty = '''@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::is_empty"]
axiom alloc.vec.Vec.is_empty
  {T : Type} (A : Type) : alloc.vec.Vec T → Result Bool'''
        ne = '''@[rust_fun
  "core::option::{core::cmp::PartialEq<core::option::Option<@T>, core::option::Option<@T>>}::ne"]
axiom core.option.Option.Insts.CoreCmpPartialEqOption.ne
  {T : Type} (cmpPartialEqInst : core.cmp.PartialEq T T) :
  Option T → Option T → Result Bool'''
        if (lean.count(empty) != 1 or lean.count(ne) != 1 or
                lean.count("core.option.Option.Insts.CoreCmpPartialEqOption.ne core.cmp.PartialEqUsize") != 1):
            raise RuntimeError("Review registration builtins")
        lean = lean.replace(empty, '''def alloc.vec.Vec.is_empty
    {T : Type} (_ : Type) (v : alloc.vec.Vec T) : Result Bool :=
  ok v.val.isEmpty''')
        lean = lean.replace(ne, '''def core.option.Option.Insts.CoreCmpPartialEqOption.ne
    (_ : core.cmp.PartialEq Std.Usize Std.Usize) (x y : Option Std.Usize) : Result Bool :=
  ok (decide (x ≠ y))''')
    elif name == "profile":
        # The pinned translator fails on borrows of structs containing
        # &'static str. Extract the type alone and the functions with the
        # type abstract, then link to that very same concrete definition.
        types = out / "types"
        types.mkdir(exist_ok=True)
        target = ["crate::ClassicalProfile"]
        ty = generate(types, name, source, ["--start-from", *target])
        lean = generate(out, name, source, ["--opaque", *target])
        hole = "axiom ClassicalProfile : Type"
        decls = re.findall(r"^structure ClassicalProfile where\n(?:  \w+ : .+\n)+", ty, re.M)
        if len(decls) != 1 or lean.count(hole) != 1:
            raise RuntimeError("missing concrete ClassicalProfile type")
        lean = lean.replace(hole, decls[0])
    else:
        lean = generate(out, name, source)
    if name == "support":
        # The two Mul dictionaries get the same Lean field name. Disambiguate
        # only the F operands read from the two base-field matrices. Lean also
        # checks each application's argument types before accepting any proof.
        for part in ("coreopsarithMulInst : core.ops.arith.Mul Self F Self",
                     "coreopsarithMulInst.mul a t\n", "coreopsarithMulInst.mul b t2\n"):
            if lean.count(part) != 1:
                raise RuntimeError("unexpected packed matrix product")
            lean = lean.replace(part, part.replace("coreopsarithMulInst", "baseMulInst"))
    if name == "progress":
        # Model the single core intrinsic on the 64-bit target by bitvector
        # reversal. The shift amount and the zero-width branch remain generated.
        old = ('@[rust_fun "core::num::{usize}::reverse_bits"]\n'
               'axiom core.num.Usize.reverse_bits : Std.Usize → Result Std.Usize')
        if lean.count(old) != 1 or lean.count('core.num.Usize.reverse_bits idx') != 1:
            raise RuntimeError("unexpected usize reversal")
        lean = lean.replace(old, """def core.num.Usize.reverse_bits (x : Std.Usize) :
    Result Std.Usize := ok ⟨x.bv.reverse⟩""")
    if name == "tablescan":
        lean += "\ndef tablescan.Error.message : tablescan.Error → String\n" + "".join(
            f"  | .{tag} => {json.dumps(text)}\n" for tag, text in TABLE_ERRORS.items())
        # The pinned backend omits Vec::clear. Vec models the element list,
        # ignoring capacity and allocator state. T is Copy in the only caller.
        old = ('@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::clear"]\n'
               'axiom alloc.vec.Vec.clear\n'
               '  {T : Type} (A : Type) : alloc.vec.Vec T → Result (alloc.vec.Vec T)')
        if (lean.count(old) != 1 or lean.count("alloc.vec.Vec.clear Global flat") != 1
                or source.count("flat.clear();") != 1):
            raise RuntimeError("unexpected Vec::clear application")
        lean = lean.replace(old, """def Global := Unit
def alloc.vec.Vec.clear {T : Type} (_ : Type) (_ : alloc.vec.Vec T) :
    Result (alloc.vec.Vec T) := ok (alloc.vec.Vec.new T)""")
    if name == "wide":
        # The backend omits core::array::map. Thread the closure state
        # left-to-right and preserve the input array's size.
        old = '''@[rust_fun "core::array::{[@T; @N]}::map"]
axiom core.array.Array.map
  {T : Type} {F : Type} {U : Type} {N : Std.Usize}
  (opsfunctionFnMutFTupleTUInst : core.ops.function.FnMut F T U) :
  Array T N → F → Result (Array U N)'''
        if lean.count(old) != 1 or lean.count("core.array.Array.map") != 2:
            raise RuntimeError("unexpected fixed-length map")
        lean = lean.replace(old, """def mapArrayItems {T F U : Type} (f : core.ops.function.FnMut F T U) :
    List T → F → Result (List U)
  | [], _ => ok []
  | x::xs, s => do
    let (y,next) ← f.call_mut s x
    let ys ← mapArrayItems f xs next
    ok (y::ys)

def core.array.Array.map {T F U : Type} {N : Std.Usize}
    (f : core.ops.function.FnMut F T U) (array : Aeneas.Std.Array T N) (state : F) :
    Result (Aeneas.Std.Array U N) := do
  let ys ← mapArrayItems f array.val state
  if h : ys.length = N.val then ok ⟨ys,h⟩ else fail .panic""")
        # Rust u64::trailing_zeros returns u32. The four exponents used
        # in the inverse routine are fixed constants, all at most 32.
        old = ('@[rust_fun "core::num::{u64}::trailing_zeros"]\n'
               'axiom core.num.U64.trailing_zeros : Std.U64 → Result Std.U32')
        if (lean.count(old) != 1 or lean.count("core.num.U64.trailing_zeros exp") != 1
                or lean.count("Std.U64.wrapping_shl 1#u64 N") != 1):
            raise RuntimeError("unexpected trailing_zeros or power shift")
        lean = lean.replace(old, """def core.num.U64.trailing_zeros (x : Std.U64) :
    Result Std.U32 := ok ⟨x.bv.ctz.setWidth 32⟩""")
        # Rust inferred i32 for the seven positive shift constants.
        # The wrapping ops library expects their 32-bit unsigned values.
        if len(re.findall(r"\.wrapping_sh[lr] \w+ (32|64)#i32", lean)) != 7:
            raise RuntimeError("unexpected wrapping shifts")
        lean = lean.replace("namespace wide\n", """namespace wide
local instance : Coe Usize U32 := ⟨UScalar.cast .U32⟩
local instance : Coe I32 U32 := ⟨fun x => ⟨x.bv⟩⟩
""")
    if name == "tuples":
        lean = lean.replace("def matches\n", "def «matches»\n")  # Lean keyword
        # Aeneas does not identify Vec::as_slice with deref. Both are
        # shared, full borrows of the same initialized elements.
        unused = '''@[rust_type "core::mem::maybe_uninit::MaybeUninit"]
axiom core.mem.maybe_uninit.MaybeUninit (T : Type) : Type'''
        view = '''@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::as_slice"]
axiom alloc.vec.Vec.as_slice
  {T : Type} (A : Type) : alloc.vec.Vec T → Result (Slice T)'''
        if (lean.count(unused) != 1 or lean.count(view) != 1 or
                lean.count("MaybeUninit") != 4 or lean.count("Vec.as_slice Global") != 4):
            raise RuntimeError("unexpected shared slice projection")
        lean = (lean[:lean.index("/-- [core::mem::maybe_uninit::MaybeUninit]")]
                + lean[lean.index(unused) + len(unused):]).replace(
            view, '''def alloc.vec.Vec.as_slice {T : Type} (_ : Type) (v : alloc.vec.Vec T) :
    Result (Slice T) := ok (Aeneas.Std.alloc.vec.Vec.deref v)''')
    if name == "curves":
        checked = """axiom core.option.Option.ok_or
  {T : Type} {E : Type} : Option T → E → Result (core.result.Result T E)"""
        if lean.count(checked) != 1:
            raise RuntimeError("review Rust Option::ok_or signature")
        lean = lean.replace(checked, checked.replace("axiom", "def") + """
  | none, e => ok (core.result.Result.Err e)
  | some t, _ => ok (core.result.Result.Ok t)""")
    if name in {"dense", "curves"}:
        # Only Option<usize>::ne occurs in the checked shape guards.
        ilog = "axiom core.num.Usize.ilog2 : Std.Usize → Result Std.U32"
        option = """axiom core.option.Option.Insts.CoreCmpPartialEqOption.ne
  {T : Type} (cmpPartialEqInst : core.cmp.PartialEq T T) :
  Option T → Option T → Result Bool"""
        if lean.count(option) != 1 or lean.count(
                "core.option.Option.Insts.CoreCmpPartialEqOption.ne") != (3 if name == "dense" else 2):
            raise RuntimeError("review Rust matrix shape equality")
        if lean.count(ilog) != 1 or lean.count("core.num.Usize.ilog2 ") != (2 if name == "dense" else 11):
            raise RuntimeError("review Rust query integer operations")
        lean = lean.replace(ilog, """def core.num.Usize.ilog2 (x : Std.Usize) :
  Result Std.U32 := if x = 0#usize then fail panic else ok ⟨BitVec.ofNat 32 x.val.log2⟩""")
        lean = lean.replace(option, option.replace("axiom", "def") + """
  | none, none => ok false
  | some a, some b => cmpPartialEqInst.ne a b
  | _, _ => ok true""")
    if name == "inventory":
        # An owned Rust string borrows its exact UTF-8 bytes. The Lean
        # model admits larger strings, which cannot be returned as slices.
        ds = ("axiom alloc.string.String.Insts.CoreOpsDerefDerefStr.deref\n"
              "  : String → Result Str")
        if lean.count(ds) != 1:
            raise RuntimeError("review String::deref in the PQ128 selector")
        lean = lean.replace(ds, ds.replace("axiom", "def") + """
  := fun s =>
    let v := (FormalProof4FHE.HasteBoots.NativeTranscript.utf8 s).map
      (fun x => (⟨BitVec.ofFin x⟩ : Std.U8))
    if h : v.length ≤ Usize.max then ok ⟨v,h⟩ else fail .panic""")
    if name == "digestbytes":
        # The formatting dictionary is never used, even on expect's panic
        # path in the pinned backend. Keep the generated function and have
        # Lean check definitional equality with the formatting-free term.
        method = "Digest512.Insts.DigestbytesSerialize.serialize"
        if lean.count('toStr\n      "fixed digest half"') != 2:
            raise RuntimeError("review Digest512 conversion expectations")
        code, = re.findall(r"^def " + re.escape(method) + r"\n.*?(?=\n\n)", lean, re.M | re.S)
        simple = code.replace("def " + method, "def halves", 1)
        simple, count = re.subn(r'core.result.Result.expect core.fmt.DebugTryFromSliceError (r1?) '
                                r'\(toStr\s+"fixed digest half"\)', r'converted \1', simple)
        if count != 2 or lean.count("end digestbytes\n") != 1:
            raise RuntimeError("review Digest512 split")
        lean = lean.replace("end digestbytes\n", """def converted {T E : Type}
    (r : core.result.Result T E) : Result T :=
  match r with
  | .Ok x => .ok x
  | .Err _ => .fail .panic

""" + simple + """

example {S O E : Type} :
    @Digest512.Insts.DigestbytesSerialize.serialize S O E = @halves S O E := rfl

end digestbytes
""")
        half = ", ".join(f"{x}#u8" for x in b"fixed digest half")
        lean = lean.replace('toStr\n      "fixed digest half"',
            f"⟨[{half}], by rcases Usize.bounds_eq with h | h <;> rw [h] <;> "
            "(first | rw [U32.max_eq] | rw [U64.max_eq]) <;> decide⟩ : Str")
    if name == "radices":
        # The Aeneas backend leaves these system-library methods abstract.
        # Use their value semantics, including both overflows and both
        # results of equality. The Lean proofs use the success cases.
        def bind(name, body):
            nonlocal lean
            decl = "axiom " + name + "\n"
            if lean.count(decl) != 1:
                raise RuntimeError("review radix adapter " + name)
            start = lean.index(decl)
            end = lean.index("\n\n", start)
            lean = lean[:start] + "def " + lean[start + len("axiom "):end] + " :=\n" + body + lean[end:]
        bind("core.num.Usize.checked_shl", """
  fun x s => ok (if s.val < Std.Usize.numBits
    then some ⟨BitVec.ofNat UScalarTy.Usize.numBits (x.val <<< s.val)⟩ else none)""")
        bind("core.num.Usize.checked_next_power_of_two", """
  fun x =>
    let y := if x.val ≤ 1 then 1 else 2 ^ ((x.val - 1).log2 + 1)
    ok (if y < Std.Usize.size then some ⟨BitVec.ofNat UScalarTy.Usize.numBits y⟩ else none)""")
        bind("core.option.Option.Insts.CoreCmpPartialEqOption.eq", """
  fun a b => match a, b with
  | some x, some y => cmpPartialEqInst.eq x y
  | none, none => ok true
  | _, _ => ok false""")
        bind("core.result.Result.ok", """
  fun r => match r with
  | .Ok a => Aeneas.Std.Result.ok (some a)
  | .Err _ => Aeneas.Std.Result.ok none""")
    if name == "comparison":
        # Retain Aeneas's default PartialEq.ne (logical negation of
        # the derived eq method) for both impls. The shared-reference
        # forwarding methods are the ones in the pinned runtime.
        start = lean.index("/-- [core::str::traits::")
        end = lean.index("/-- Trait implementation: [core::str::traits::", start)
        raw = lean[start:end]
        if raw.count("axiom Str.Insts.CoreCmpPartialEqStr.") != 2:
            raise RuntimeError("review str equality in comparisons")
        lean = lean[:start] + lean[end:]
        lean = lean.replace("eq := Str.Insts.CoreCmpPartialEqStr.eq",
                            "eq := fixed.Str.Insts.CoreCmpPartialEqStr.eq")
        for field in ("Str.Insts.CoreCmpPartialEqStr", "Digest512.Insts.CoreCmpPartialEqDigest512"):
            needle = "  ne := " + field + ".ne\n"
            if lean.count(needle) != 1:
                raise RuntimeError("review comparison dispatch")
            lean = lean.replace(needle, "")
        needle = ("axiom Digest512.Insts.CoreCmpPartialEqDigest512.ne\n"
                  "  : Digest512 → Digest512 → Result Bool\n")
        if lean.count(needle) != 1:
            raise RuntimeError("review Digest512 inequality")
        start = lean.rindex("/--", 0, lean.index(needle))
        lean = lean[:start] + lean[lean.index(needle) + len(needle):]
        call = "Digest512.Insts.CoreCmpPartialEqDigest512.ne left right"
        if lean.count(call) != 1:
            raise RuntimeError("review derived digest comparison call")
        lean = lean.replace(call, "(Digest512.Insts.CoreCmpPartialEqDigest512).ne left right")
    if name in {"fixed", "inventory"}:
        # Rust str equality compares its UTF-8 bytes.
        eq = "axiom Str.Insts.CoreCmpPartialEqStr.eq : Str → Str → Result Bool"
        if lean.count(eq) != 1:
            raise RuntimeError("review profile string comparison")
        lean = lean.replace(eq, eq.replace("axiom", "def") + """
  := fun a b => ok (decide (a.val.map (fun x => x.bv.toFin) =
                              b.val.map (fun x => x.bv.toFin)))""")
        # Use literal bytes with a kernel-checked bound for these
        # ASCII strings. No evaluation plugin is needed for the bound.
        def rust_string(match):
            bs = ", ".join(str(x) + "#u8" for x in match[1].encode("ascii"))
            return f"(⟨[{bs}], by rcases Usize.bounds_eq with h | h <;> rw [h] <;> (first | rw [U32.max_eq] | rw [U64.max_eq]) <;> decide⟩ : Str)"

        lean, count = re.subn(r'toStr\s+"([a-z0-9-]+)"', rust_string, lean)
        if count != (4 if name == "fixed" else 3):
            raise RuntimeError("review ASCII profile literals")
    if (lean.count("import Aeneas\n") != 1 or
            re.search(r"\b(axiom|opaque|sorry|sorryAx|admit|native_decide|partial|unsafe)\b", lean)):
        raise RuntimeError(f"unexpected {name} translation")
    # Rust identifiers that are Lean keywords must be quoted in Lean.
    lean = re.sub(r"\bover\b", "«over»", lean)
    return "section\n" + lean.replace("import Aeneas\n", "") + "\nend\n"


def sampler_proof(out):
    """Use the existing constructor and callback proofs for this sysroot."""
    def shared(name):
        return PINNED[name].read_text().replace("hasteboots_sampler", "sampler")

    # This Rust sysroot emits wrapping_add for the ceil increment. The
    # constructor proof supplies the bound needed for equality with Nat.add.
    ctor = out / "Constructor.lean"
    ctor.write_text(shared("CONSTRUCTOR_PROOF"))
    run(["patch", "-s", "--batch", "--fuzz=0", "-p0", "-i", PROOFS / "constructor.patch"],
        out / "constructor.log", out)
    transcript = shared("CALLBACK_TRANSCRIPT").replace("open FormalProof4FHE.HasteBoots\n", "")
    prefix = transcript[:transcript.index("/-- A successful diagnostic callback collection")]
    start = transcript.index("theorem goldilocks_sampler_configuration")
    config = transcript[start:transcript.index("/--", start)]
    return "\n".join([ctor.read_text(), shared("CALLBACK_PROOF"), prefix, config,
                     "end HasteBootsSamplerDiagnostic\n"])


THEOREMS = [
    "ProjectedRoster.keys", "ProjectedRoster.columns", "ProjectedRoster.single",
    "ProjectedRoster.extracted", "ProjectedRoster.acc", "ProjectedRoster.one_gate",
    "ProjectedRoster.multiple", "ProjectedRoster.methods",
    "ProjectedPublic.parameters", "ProjectedPublic.size", "ProjectedPublic.ready",
    "ProjectedPublic.success",
    "ProjectedPublic.inputs", "ProjectedPublic.accumulator", "ProjectedPublic.unique",
    "ProjectedPublic.postedAt", "ProjectedPublic.posted", "ProjectedPublic.represents",
    "ProjectedPublic.Ticket.same", "ProjectedPublic.Ticket.failure", "ProjectedPublic.Ticket.recoverAt", "ProjectedPublic.Ticket.recover",
    "ProjectedPublic.Verifier.accepted", "ProjectedPublic.Verifier.Profile.ready", "ProjectedPublic.Verifier.Foreign.localCalls",
    "ProjectedPublic.Verifier.arguments", "ProjectedPublic.Verifier.called",
    "ProjectedPublic.Verifier.Publication.reconstruct", "ProjectedPublic.Verifier.Publication.circuits",
    "ProjectedPublic.Verifier.Registered.deterministic", "ProjectedPublic.Verifier.Registered.reconstructed", "ProjectedPublic.Verifier.Registered.linked",
    "ProjectedPublic.Trial.Registered.covered", "ProjectedPublic.Trial.Registered.envelope", "ProjectedPublic.Trial.Registered.pq128",
    "ProjectedTyped.root", "ProjectedTyped.faithful", "ProjectedTyped.Projects.vector",
    "ProjectedTyped.two",
    "ProjectedTyped.hashes", "ProjectedTyped.limbs", "ProjectedTyped.indices",
    "ProjectedTyped.extensions", "ProjectedTyped.header", "ProjectedTyped.tree",
    "ProjectedTyped.round", "ProjectedTyped.authenticated", "ProjectedTyped.projected",
    "ProjectedTyped.project_injective",
    "ProjectedTyped.first", "ProjectedTyped.second", "ProjectedTyped.verified",
    "ProjectedTyped.canonical_bytes",
    "ProjectedTyped.Storage.gold_injective", "ProjectedTyped.Storage.wrapped_injective", "ProjectedTyped.Storage.coefficients",
    "ProjectedTyped.Storage.cipher_injective", "ProjectedTyped.Storage.actual", "ProjectedTyped.Storage.unique",
    "ProjectedTyped.columns", "ProjectedTyped.profile", "ProjectedTyped.constant",
    "ProjectedTyped.metadata",
    "ProjectedTyped.submitted_payload", "ProjectedTyped.read_row", "ProjectedTyped.read_handoff",
    "ProjectedTyped.correct",
    "ProjectedTyped.Submission.header", "ProjectedTyped.Submission.positive", "ProjectedTyped.Submission.failure",
    "ProjectedTyped.Trial.Registered.covered", "ProjectedTyped.Trial.Registered.envelope", "ProjectedTyped.Trial.Registered.pq128",
    "ProjectedTyped.PublicMemory.wire_inj", "ProjectedTyped.PublicMemory.gate_inj", "ProjectedTyped.PublicMemory.output_inj",
    "ProjectedTyped.PublicMemory.vec_eq", "ProjectedTyped.PublicMemory.program_inj", "ProjectedTyped.PublicMemory.coefficient_inj",
    "ProjectedTyped.PublicMemory.array_inj", "ProjectedTyped.PublicMemory.contents_inj", "ProjectedTyped.PublicMemory.distinct",
    "ProjectedTyped.PublicMemory.placed",
    "ProjectedTyped.PublicMemory.built", "ProjectedTyped.PublicMemory.contentsOf_inj", "ProjectedTyped.PublicMemory.readMany",
    "ProjectedTyped.PublicMemory.reading", "ProjectedTyped.PublicMemory.full", "ProjectedTyped.PublicMemory.coherent",
    "ProjectedTyped.PublicMemory.bytes_inj", "ProjectedTyped.PublicMemory.commit_inj", "ProjectedTyped.PublicMemory.roots_inj",
    "ProjectedTyped.PublicMemory.main_eq", "ProjectedTyped.PublicMemory.switch_inj", "ProjectedTyped.PublicMemory.key_inj",
    "ProjectedTyped.PublicMemory.setup_eq", "ProjectedTyped.PublicMemory.written", "ProjectedTyped.PublicMemory.rendered",
    "ProjectedTyped.PublicMemory.key_data", "ProjectedTyped.PublicMemory.arguments",
    "ProjectedTyped.PublicMemory.number_inj", "ProjectedTyped.PublicMemory.flag_inj", "ProjectedTyped.PublicMemory.owned_inj",
    "ProjectedTyped.PublicMemory.literal_text", "ProjectedTyped.PublicMemory.literal_inj", "ProjectedTyped.PublicMemory.str_inj",
    "ProjectedTyped.PublicMemory.optionalSize_inj", "ProjectedTyped.PublicMemory.family_inj", "ProjectedTyped.PublicMemory.projection_inj",
    "ProjectedTyped.PublicMemory.array_eq", "ProjectedTyped.PublicMemory.role_inj", "ProjectedTyped.PublicMemory.specification_inj",
    "ProjectedTyped.PublicMemory.descriptor_eq",
    "ProjectedTyped.PublicMemory.vector_eq", "ProjectedTyped.PublicMemory.sizes_inj", "ProjectedTyped.PublicMemory.stored_sizes",
    "ProjectedTyped.PublicMemory.scalar_inj", "ProjectedTyped.PublicMemory.stored_schedule", "ProjectedTyped.PublicMemory.schedule_inj",
    "ProjectedTyped.PublicMemory.stored_lift", "ProjectedTyped.PublicMemory.lift_inj", "ProjectedTyped.PublicMemory.stored_inner",
    "ProjectedTyped.PublicMemory.kind_inj", "ProjectedTyped.PublicMemory.stored_string", "ProjectedTyped.PublicMemory.stored_basis",
    "ProjectedTyped.PublicMemory.fold_inj", "ProjectedTyped.PublicMemory.stored_fold", "ProjectedTyped.PublicMemory.stored_matrix",
    "ProjectedTyped.PublicMemory.matrix_inj",
    "ProjectedTyped.PublicMemory.role_eq", "ProjectedTyped.PublicMemory.material_inj", "ProjectedTyped.PublicMemory.role_data",
    "ProjectedTyped.PublicMemory.material_data", "ProjectedTyped.PublicMemory.receivers",
    "ProjectedTyped.PublicMemory.suite_bytes", "ProjectedTyped.PublicMemory.main_count", "ProjectedTyped.PublicMemory.switching_count",
    "ProjectedTyped.PublicMemory.destructure", "ProjectedTyped.PublicMemory.selected", "ProjectedTyped.PublicMemory.geometries",
    "ProjectedTyped.PublicMemory.parameters", "ProjectedTyped.PublicMemory.configured",
    "ProjectedTyped.PublicMemory.cells_unique", "ProjectedTyped.PublicMemory.proof_valid", "ProjectedTyped.PublicMemory.user",
    "ProjectedTyped.PublicMemory.reside",
    "ProjectedTyped.PublicMemory.public_args", "ProjectedTyped.PublicMemory.determined", "ProjectedTyped.PublicMemory.recovered",
    "ProjectedTyped.PublicMemory.entries", "ProjectedTyped.PublicMemory.graphs",
    "ProjectedTyped.Execution.api", "ProjectedTyped.Execution.profile", "ProjectedTyped.Execution.simulated",
    "ProjectedTyped.Execution.accepted", "ProjectedTyped.Execution.header", "ProjectedTyped.Execution.ready",
    "ProjectedTyped.Execution.replay", "ProjectedTyped.Execution.wrong_output",
    "ProjectedTyped.Execution.Same.cons", "ProjectedTyped.Execution.Same.list", "ProjectedTyped.Execution.Same.vec",
    "ProjectedTyped.Execution.Same.array2", "ProjectedTyped.Execution.Same.gold", "ProjectedTyped.Execution.Same.uint32",
    "ProjectedTyped.Execution.Same.extension", "ProjectedTyped.Execution.Same.digest", "ProjectedTyped.Execution.Same.id",
    "ProjectedTyped.Execution.Same.ciphertext", "ProjectedTyped.Execution.Same.zero", "ProjectedTyped.Execution.Same.marker",
    "ProjectedTyped.Execution.Same.Commitment", "ProjectedTyped.Execution.Same.PackedProof", "ProjectedTyped.Execution.Same.ZeroProof",
    "ProjectedTyped.Execution.Same.BatchedCanonicalRelationProof", "ProjectedTyped.Execution.Same.CubicPoly", "ProjectedTyped.Execution.Same.LayerProof",
    "ProjectedTyped.Execution.Same.LookupProof", "ProjectedTyped.Execution.Same.VirtualMultProof", "ProjectedTyped.Execution.Same.VirtualCmuxProof",
    "ProjectedTyped.Execution.Same.VirtualCmuxDeferredProof", "ProjectedTyped.Execution.Same.Directory", "ProjectedTyped.Execution.Same.MerkleMultiProof",
    "ProjectedTyped.Execution.Same.Opening", "ProjectedTyped.Execution.Same.Round", "ProjectedTyped.Execution.Same.Authentication",
    "ProjectedTyped.Execution.Same.Proof", "ProjectedTyped.Execution.Same.Extraction", "ProjectedTyped.Execution.Same.VirtualDeferredBackendProof",
    "ProjectedTyped.Execution.Same.VirtualGkrPayload", "ProjectedTyped.Execution.Same.VirtualGkrProof", "ProjectedTyped.Execution.Same.SharedKeyFoldedRelationProof",
    "ProjectedTyped.Execution.Same.FusedBatchVirtualMultProof", "ProjectedTyped.Execution.Same.BatchedVirtualFusedBackendProof", "ProjectedTyped.Execution.Same.BatchedVirtualGkrPayload",
    "ProjectedTyped.Execution.Same.BatchedVirtualGkrProof", "ProjectedTyped.Execution.Same.FusedPrefixMonomialProof", "ProjectedTyped.Execution.Same.PrefixVirtualGkrPayload",
    "ProjectedTyped.Execution.Same.PrefixVirtualGkrProof", "ProjectedTyped.Execution.Same.WiredPrefixVirtualGkrProof",
    "ProjectedTyped.Execution.proof_normalized", "ProjectedTyped.Execution.proof_fixed", "ProjectedTyped.Execution.proof_relocated",
    "ProjectedTyped.Execution.heap_fixed", "ProjectedTyped.Execution.fixed",
    "ProjectedTyped.Execution.Game.Registered.replayed", "ProjectedTyped.Execution.Game.Registered.envelope", "ProjectedTyped.Execution.Game.Registered.pq128",
    "ProjectedTyped.PublicMemory.query_edit", "ProjectedTyped.PublicMemory.role_edits", "ProjectedTyped.PublicMemory.base_bytes",
    "ProjectedTyped.PublicMemory.encode_converted", "ProjectedTyped.PublicMemory.profile_hash", "ProjectedTyped.PublicMemory.roles_bound",
    "ProjectedTyped.Execution.Device.computed", "ProjectedTyped.Execution.Device.physical", "ProjectedTyped.Execution.began",
    "ProjectedTyped.Execution.Ready.funded", "ProjectedTyped.Execution.Ready.wrong",
    "ProjectedTyped.Execution.Experiment.Registered.prepared", "ProjectedTyped.Execution.Experiment.Registered.envelope", "ProjectedTyped.Execution.Experiment.Registered.pq128",
    "ProjectedTyped.Execution.Monitor.replay",
    "ProjectedTyped.Execution.Local.observed", "ProjectedTyped.Execution.Experiment.Instrumented.observed", "ProjectedTyped.Execution.Experiment.Instrumented.envelope",
    "ProjectedTyped.Execution.Experiment.Instrumented.pq128",
    "ProjectedTyped.Execution.Device.returns", "ProjectedTyped.Execution.Device.success", "ProjectedTyped.Execution.Device.matched",
    "ProjectedTyped.Execution.Experiment.unchanged",
    "ProjectedTyped.Execution.helper", "ProjectedTyped.Execution.translated", "ProjectedTyped.Execution.roster",
    "ProjectedTyped.Execution.batchRoster",
    "ProjectedTyped.Execution.Representation.foreign", "ProjectedTyped.Execution.Representation.tracked", "ProjectedTyped.Execution.Refinement.local",
    "ProjectedTyped.Execution.Experiment.Refined.instrumented", "ProjectedTyped.Execution.Experiment.Refined.observed", "ProjectedTyped.Execution.Experiment.Refined.envelope",
    "ProjectedTyped.Execution.Experiment.Refined.pq128",
    "ProjectedTyped.Execution.Helper.wrapper", "ProjectedTyped.Execution.wrapperResult", "ProjectedTyped.Execution.Inspected.simulated",
    "ProjectedTyped.Execution.CheckedReturn.local", "ProjectedTyped.Execution.Experiment.Pathwise.instrumented", "ProjectedTyped.Execution.Experiment.Pathwise.observed",
    "ProjectedTyped.Execution.Experiment.Pathwise.envelope", "ProjectedTyped.Execution.Experiment.Pathwise.pq128",
    "ProjectedTyped.Execution.digestVector", "ProjectedTyped.Execution.digestRows", "ProjectedTyped.Execution.projected",
    "ProjectedTyped.Execution.written", "ProjectedTyped.Execution.recoveredWords", "ProjectedTyped.Execution.readGates",
    "ProjectedTyped.Execution.gatesUnique",
    "ProjectedTyped.Execution.build", "ProjectedTyped.Execution.Built.unique", "ProjectedTyped.Execution.Built.fields_of_widths", "ProjectedTyped.Execution.Built.fields",
    "ProjectedTyped.Execution.Built.packets",
    "ProjectedTyped.Execution.format", "ProjectedTyped.Execution.currentProof", "ProjectedTyped.Execution.measured",
    "ProjectedTyped.Execution.determined",
    "ProjectedTyped.Execution.inside_direct", "ProjectedTyped.Execution.Derived.unique", "ProjectedTyped.Execution.derived",
    "ProjectedTyped.Execution.Inspected.initial", "ProjectedTyped.Execution.Measured.inside", "ProjectedTyped.Execution.Measured.dimensions",
    "ProjectedTyped.Execution.Roles.published", "ProjectedTyped.Execution.Audited.checked",
    "ProjectedTyped.Execution.Experiment.from_roles", "ProjectedTyped.Execution.Experiment.pq128_of_roles",
    "ProjectedTyped.Execution.Entries.measured", "ProjectedTyped.Execution.Entries.dimensions", "ProjectedTyped.Execution.ByEntry.audited",
    "ProjectedTyped.Execution.Experiment.pq128_of_entries",
    "ProjectedTyped.Execution.rows_short", "ProjectedTyped.Execution.rows_stored", "ProjectedTyped.Execution.rows_projected",
    "ProjectedTyped.Execution.row_matrix",
    "ProjectedTyped.Execution.batch_matrices", "ProjectedTyped.Execution.prefix_matrices", "ProjectedTyped.Execution.switch_matrices",
    "ProjectedTyped.Execution.PacketCell.initial", "ProjectedTyped.Execution.PacketCell.enter", "ProjectedTyped.Execution.PacketCell.kept",
    "ProjectedTyped.Execution.PacketCell.verifier", "ProjectedTyped.Execution.packet_outer", "ProjectedTyped.Execution.packet_rebased",
    "ProjectedTyped.Execution.PacketCell.batch", "ProjectedTyped.Execution.PacketCell.nand", "ProjectedTyped.Execution.PacketCell.wired",
    "ProjectedTyped.Execution.switch_emitted", "ProjectedTyped.Execution.PacketCell.switch", "ProjectedTyped.Execution.PacketCell.switch_fields",
    "ProjectedTyped.Execution.PacketCell.rotation_fields", "ProjectedTyped.Execution.PacketCell.prefix_fields",
    "ProjectedTyped.Execution.Reference.enter", "ProjectedTyped.Execution.Reference.kept", "ProjectedTyped.Execution.reference_fields",
    "ProjectedTyped.Execution.References.supplied",
    "ProjectedTyped.Execution.References.inside", "ProjectedTyped.Execution.References.dimensions", "ProjectedTyped.Execution.ByReference.checked",
    "ProjectedTyped.Execution.Experiment.pq128_of_references",
    "ProjectedTyped.Execution.bits_exact", "ProjectedTyped.Execution.response_exact", "ProjectedTyped.Execution.rotation_config",
    "ProjectedTyped.Execution.rotation_digits", "ProjectedTyped.Execution.switching_digits", "ProjectedTyped.Execution.profile_records",
    "ProjectedTyped.Execution.checked_times", "ProjectedTyped.Execution.selected_base", "ProjectedTyped.Execution.validation_passes",
    "ProjectedTyped.Execution.make_radix", "ProjectedTyped.Execution.next_728", "ProjectedTyped.Execution.make_rotation",
    "ProjectedTyped.Execution.make_switch", "ProjectedTyped.Execution.count_terminates", "ProjectedTyped.Execution.digits_return",
    "ProjectedTyped.Execution.unpack_bits", "ProjectedTyped.Execution.release_decomposition", "ProjectedTyped.Execution.release_rotation",
    "ProjectedTyped.Execution.release_switching",
    "ProjectedTyped.Execution.AtCall.references", "ProjectedTyped.Execution.initialized", "ProjectedTyped.Execution.AtCall.dimensions",
    "ProjectedTyped.Execution.ByArgument.references", "ProjectedTyped.Execution.Experiment.pq128_of_arguments", "ProjectedTyped.Execution.Experiment.pq128_table",
    "ProjectedTyped.Execution.named_reference", "ProjectedTyped.Execution.Runtime.seed", "ProjectedTyped.Execution.reachable_front",
    "ProjectedTyped.Execution.rotation_inputs",
    "ProjectedTyped.Execution.counted_rows", "ProjectedTyped.Execution.counted", "ProjectedTyped.Execution.Inspected.packetData",
    "ProjectedTyped.Execution.Inspected.atCall", "ProjectedTyped.Execution.ByParents.arguments", "ProjectedTyped.Execution.Experiment.pq128_of_parents",
    "ProjectedTyped.Execution.Experiment.pq128_of_host", "ProjectedTyped.Execution.Experiment.pq128_host_table",
    "ProjectedTyped.Execution.Symbols.limited",
    "ProjectedTyped.Execution.ValuesAt.inspected", "ProjectedTyped.Execution.ByValues.parents",
    "ProjectedTyped.Execution.ByValues.checked", "ProjectedTyped.Execution.Experiment.from_values", "ProjectedTyped.Execution.Experiment.pq128_of_values",
    "ProjectedTyped.Execution.Experiment.pq128_services",
    "ProjectedTyped.Execution.ValuesAt.inside",
    "ProjectedTyped.Execution.ValuesAt.returned", "ProjectedTyped.Execution.ValuesAt.exposes",
    "ProjectedTyped.Execution.CertifiedReturn.observed", "ProjectedTyped.Execution.Experiment.Receipts.observed",
    "ProjectedTyped.Execution.Experiment.Receipts.envelope", "ProjectedTyped.Execution.Experiment.pq128_of_receipts", "ProjectedTyped.Execution.Experiment.pq128_service_receipts",
    "ProjectedTyped.Execution.Gkr.pair", "ProjectedTyped.Execution.Gkr.top_pairs", "ProjectedTyped.Execution.Gkr.children",
    "ProjectedTyped.Execution.Gkr.counts_iff", "ProjectedTyped.Execution.Gkr.size",
    "ProjectedTyped.Execution.Gkr.path_eq", "ProjectedTyped.Execution.Gkr.recorded", "ProjectedTyped.Execution.Gkr.forced",
    "ProjectedTyped.Execution.Gkr.validated", "ProjectedTyped.Execution.Gkr.Decoded.unique", "ProjectedTyped.Execution.Gkr.Accepted.path",
    "ProjectedTyped.Execution.Gkr.tables",
    "ProjectedTyped.Execution.Gkr.read_iff", "ProjectedTyped.Execution.Gkr.Ready.submitted", "ProjectedTyped.Execution.Gkr.Ready.batch",
    "ProjectedTyped.Execution.Gkr.Ready.single",
    "ProjectedTyped.Execution.Packed.sequence_iff", "ProjectedTyped.Execution.Packed.rows_iff", "ProjectedTyped.Execution.Packed.packet_iff",
    "ProjectedTyped.Execution.Packed.sizes", "ProjectedTyped.Execution.Packed.recorded", "ProjectedTyped.Execution.Packed.Verified.present",
    "ProjectedTyped.Execution.Packed.product_iff",
    "ProjectedTyped.Execution.Packed.entry", "ProjectedTyped.Execution.Packed.all", "ProjectedTyped.Execution.Packed.visited",
    "ProjectedTyped.Execution.Packed.Series.present",
    "ProjectedTyped.Execution.Packed.Examined.present", "ProjectedTyped.Execution.Packed.Series.single", "ProjectedTyped.Execution.Packed.Series.folded",
    "ProjectedTyped.Execution.Packed.located",
    "ProjectedTyped.Execution.Packed.claim_iff", "ProjectedTyped.Execution.Packed.reply_iff", "ProjectedTyped.Execution.Packed.late_iff",
    "ProjectedTyped.Execution.Packed.executed",
    "ProjectedTyped.Execution.Packed.Switch.executed", "ProjectedTyped.Execution.Packed.Gate.executed", "ProjectedTyped.Execution.Packed.Last.executed",
    "ProjectedTyped.Execution.Packed.gather_iff", "ProjectedTyped.Execution.Packed.gather_some", "ProjectedTyped.Execution.Packed.Shared.atGate_iff",
    "ProjectedTyped.Execution.Packed.Shared.folded_iff", "ProjectedTyped.Execution.Packed.Shared.present",
    "ProjectedTyped.Execution.Packed.one16_present", "ProjectedTyped.Execution.Packed.one17_present", "ProjectedTyped.Execution.Packed.many16_present",
    "ProjectedTyped.Execution.Packed.many17_present",
    "ProjectedTyped.Execution.PrefixApi.version", "ProjectedTyped.Execution.PrefixApi.other", "ProjectedTyped.Execution.Form.bounds",
    "ProjectedTyped.Execution.Form.domain", "ProjectedTyped.Execution.Form.unique",
    "ProjectedTyped.Execution.Form.Calls.read",
    "ProjectedTyped.Execution.Form.Check.receipt", "ProjectedTyped.Execution.Documented.certified", "ProjectedTyped.Execution.Experiment.Documents.receipts",
    "ProjectedTyped.Execution.Experiment.Documents.envelope", "ProjectedTyped.Execution.Experiment.pq128_of_documents", "ProjectedTyped.Execution.Experiment.pq128_service_documents",
    "ProjectedTyped.Execution.ScreenReturn.reviewed",
    "ProjectedTyped.Execution.ScreenReturn.observed", "ProjectedTyped.Execution.Experiment.of_reviewed",
    "ProjectedTyped.Execution.Experiment.Screened.observed",
    "ProjectedTyped.Execution.Experiment.Screened.envelope", "ProjectedTyped.Execution.Experiment.pq128_of_screened", "ProjectedTyped.Execution.Experiment.pq128_service_screened",
    "ProjectedTyped.Execution.Gkr.scalar_draw", "ProjectedTyped.Execution.Gkr.announced", "ProjectedTyped.Execution.Gkr.consecutive",
    "ProjectedTyped.Execution.Gkr.sampled",
    "ProjectedTyped.Execution.Gkr.product", "ProjectedTyped.Execution.Gkr.products", "ProjectedTyped.Execution.Gkr.tickets",
    "ProjectedTyped.Execution.Gkr.cubics", "ProjectedTyped.Execution.Gkr.playLayer", "ProjectedTyped.Execution.Gkr.agrees",
    "ProjectedTyped.Execution.Gkr.Methods.accepted", "ProjectedTyped.Execution.Gkr.Played.retry_free",
    "ProjectedTyped.Execution.Gkr.Methods.played",
    "ProjectedTyped.Execution.Gkr.Methods.rotation_played", "ProjectedTyped.Execution.Gkr.Methods.switching_played",
    "ProjectedTyped.Execution.Gkr.listed", "ProjectedTyped.Execution.Gkr.rotation_catalog", "ProjectedTyped.Execution.Gkr.switching_catalog",
    "ProjectedTyped.Execution.Gkr.column_value", "ProjectedTyped.Execution.Gkr.Played.equation",
    "ProjectedTyped.Execution.Gkr.Projection.weighted",
    "ProjectedTyped.Execution.Gkr.Executed.accepted", "ProjectedTyped.Execution.Gkr.Played.final",
    "ProjectedTyped.Execution.Gkr.Executed.front", "ProjectedTyped.Execution.Gkr.Executed.back", "ProjectedTyped.Execution.Gkr.Final.main_terminal",
    "ProjectedTyped.Execution.Gkr.Final.key_terminal",
    "ProjectedTyped.Execution.Gkr.cell_value",
    "ProjectedTyped.Execution.Gkr.Copied.read",
    "ProjectedTyped.Execution.Gkr.Partition.coords",
    "ProjectedTyped.Execution.Gkr.Issued.broadcast",
    "ProjectedTyped.Execution.Gkr.Stage.executed",
    "ProjectedTyped.Execution.Gkr.Issued.at_point",
    "ProjectedTyped.Execution.Gkr.Final.rotation_verified",
    "ProjectedTyped.Execution.Gkr.Final.switching_verified",
    "ProjectedTyped.Execution.Gkr.Stage.rotation",
    "ProjectedTyped.Execution.Gkr.Stage.switching",
    "ProjectedTyped.Execution.Gkr.Segment.verified",
    "ProjectedTyped.Execution.Gkr.RoleChecks.checked",
    "ProjectedTyped.Execution.Form.Regular.of_segments",
    "ProjectedTyped.Execution.Packed.prime",
    "ProjectedTyped.Execution.Packed.turn",
    "ProjectedTyped.Execution.Packed.turns",
    "ProjectedTyped.Execution.Packed.accepted",
    "ProjectedTyped.Execution.Packed.checked",
    "ProjectedTyped.Execution.Packed.checked_direct",
    "ProjectedTyped.Execution.Packed.checked_late",
    "ProjectedTyped.Execution.Packed.Checked.plain",
    "ProjectedTyped.Execution.Packed.Checked.product",
    "ProjectedTyped.Execution.Packed.trial_check",
    "ProjectedTyped.Execution.Packed.walk",
    "ProjectedTyped.Execution.Packed.by_index",
    "ProjectedTyped.Execution.Packed.weights_single",
    "ProjectedTyped.Execution.Packed.weights_six",
    "ProjectedTyped.Execution.Packed.Folding.one",
    "ProjectedTyped.Execution.Packed.Folding.six",
    "ProjectedTyped.Execution.Packed.six_checked",
    "ProjectedTyped.Execution.Packed.Folding.checked",
    "ProjectedTyped.Execution.Packed.point",
    "ProjectedTyped.Execution.Packed.Asked.at_point",
    "ProjectedTyped.Execution.Packed.Copy.value",
    "ProjectedTyped.Execution.Packed.shared_value",
    "ProjectedTyped.Execution.Packed.direct_value",
    "ProjectedTyped.Execution.Packed.Checked.bound",
    "ProjectedTyped.Execution.Packed.Six.bound",
    "ProjectedTyped.Execution.Packed.DirectRun.examined",
    "ProjectedTyped.Execution.Packed.DirectRun.verified",
    "ProjectedTyped.Execution.Packed.FoldRun.single",
    "ProjectedTyped.Execution.Packed.FoldRun.many",
    "ProjectedTyped.Execution.Packed.coordinates",
    "ProjectedTyped.Execution.Packed.sample",
    "ProjectedTyped.Execution.Packed.Coordinates.verified",
    "ProjectedTyped.Execution.Packed.lane_read",
    "ProjectedTyped.Execution.Packed.digit_rows",
    "ProjectedTyped.Execution.Packed.InputRun.verified",
    "ProjectedTyped.Execution.Packed.EndRun.present",
    "ProjectedTyped.Execution.Packed.EndRun.checked",
    "ProjectedTyped.Execution.Packed.ExtractRun.present",
    "ProjectedTyped.Execution.Packed.ExtractRun.verified",
    "ProjectedTyped.Execution.Packed.ExtractRun.widths",
    "ProjectedTyped.Execution.Packed.output_words",
    "ProjectedTyped.Execution.Packed.OutputAt.words",
    "ProjectedTyped.Execution.Built.switch_words",
    "ProjectedTyped.Execution.Packed.KeyAt.verified",
    "ProjectedTyped.Execution.Packed.KeyCall.present",
    "ProjectedTyped.Execution.Packed.KeyCall.verified",
    "ProjectedTyped.Execution.Packed.Parts.roleChecks",
    "ProjectedTyped.Execution.Packed.batch_switch",
    "ProjectedTyped.Execution.Packed.direct_switch",
    "ProjectedTyped.Execution.Packed.single_switch",
    "ProjectedTyped.Execution.Packed.asked_point",
    "ProjectedTyped.Execution.Packed.asked_single",
    "ProjectedTyped.Execution.Packed.Issued.columnAt",
    "ProjectedTyped.Execution.Packed.Issued.value",
    "ProjectedTyped.Execution.Packed.Issued.recorded",
    "ProjectedTyped.Execution.Packed.Issued.single",
    "ProjectedTyped.Execution.Packed.Issued.byte",
    "ProjectedTyped.Execution.Packed.MonoIssued.linked",
    "ProjectedTyped.Execution.Packed.CyclicRun.verified",
    "ProjectedTyped.Execution.Packed.MonoRun.present",
    "ProjectedTyped.Execution.Packed.MonoRun.verified",
    "ProjectedTyped.Execution.Packed.plan_for",
    "ProjectedTyped.Execution.Packed.Prepared.front",
    "ProjectedTyped.Execution.Packed.allow",
    "ProjectedTyped.Execution.Built.front",
    "ProjectedTyped.Execution.Built.accumulator_words",
    "ProjectedTyped.Execution.Packed.GateRun.present",
    "ProjectedTyped.Execution.Packed.GateRun.verified",
    "ProjectedTyped.Execution.Packed.one16_fields",
    "ProjectedTyped.Execution.Packed.one17_fields",
    "ProjectedTyped.Execution.Packed.many16_fields",
    "ProjectedTyped.Execution.Packed.many17_fields",
    "ProjectedTyped.Execution.Packed.GateCall.present",
    "ProjectedTyped.Execution.Packed.direct_rotation",
    "ProjectedTyped.Execution.Packed.batch_rotation",
    "ProjectedTyped.Execution.Packed.PrefixFront.group",
    "ProjectedTyped.Execution.Built.finish_group",
    "ProjectedTyped.Execution.Packed.Stages.stage",
    "ProjectedTyped.Execution.Packed.Stage.asIssued",
    "ProjectedTyped.Execution.Packed.Stage.byteRows",
    "ProjectedTyped.Execution.Packed.PrefixStages.placed",
    "ProjectedTyped.Execution.Packed.Issued.prior",
    "ProjectedTyped.Execution.Packed.PrefixIssued.linked",
    "ProjectedTyped.Execution.Packed.Issued.finish",
    "ProjectedTyped.Execution.Packed.FinishRun.verified",
    "ProjectedTyped.Execution.Packed.PrefixMono.present",
    "ProjectedTyped.Execution.Packed.PrefixMono.verified",
    "ProjectedTyped.Execution.Packed.PrefixRun.present",
    "ProjectedTyped.Execution.Packed.PrefixRun.verified",
    "ProjectedTyped.Execution.Packed.single_prefix",
    "ProjectedTyped.Execution.Packed.batch_prefix",
    "ProjectedTyped.Execution.Gkr.Both.ready",
    "ProjectedTyped.Execution.Gkr.Both.segments",
    "ProjectedTyped.Execution.Packed.DirectAt.run",
    "ProjectedTyped.Execution.Packed.FoldAt.run",
    "ProjectedTyped.Execution.Packed.FoldRun.once",
    "ProjectedTyped.Execution.Packed.FoldRun.six",
    "ProjectedTyped.Execution.Form.Played.calls",
    "ProjectedTyped.Execution.Form.Played.read",
    "ProjectedTyped.Execution.Form.Played.verified_widths", "ProjectedTyped.Execution.Form.Played.verified",
    "ProjectedTyped.Execution.Packed.Complete.checked",
    "ProjectedTyped.Execution.Form.Played.routed",
    "ProjectedTyped.Execution.Packed.Complete.computed",
    "ProjectedTyped.Execution.Form.Played.computed",
    "ProjectedTyped.Execution.Form.byFields",
    "ProjectedTyped.Execution.Playback.of_history",
    "ProjectedTyped.Execution.ValuesAt.playback",
    "ProjectedTyped.Execution.Experiment.Replayed.observed",
    "ProjectedTyped.Execution.Experiment.Replayed.envelope",
    "ProjectedTyped.Execution.Experiment.pq128_of_replayed",
    "ProjectedTyped.Execution.Experiment.pq128_service_replayed",
    "ProjectedTyped.Execution.Gkr.print_coin",
    "ProjectedTyped.Execution.Gkr.print_post",
    "ProjectedTyped.Execution.Gkr.print_cubics",
    "ProjectedTyped.Execution.Gkr.print_layer",
    "ProjectedTyped.Execution.Gkr.print_tree",
    "ProjectedTyped.Execution.Gkr.Methods.printed",
    "ProjectedTyped.Execution.Gkr.Methods.tree",
    "ProjectedTyped.Execution.Gkr.print_pair",
    "ProjectedTyped.Execution.Gkr.print_requests",
    "ProjectedTyped.Execution.Gkr.Methods.requests",
    "ProjectedTyped.Execution.Gkr.Methods.lookup",
    "ProjectedTyped.Execution.Gkr.Stage.writes",
    "ProjectedTyped.Execution.Gkr.countBytes_eq",
    "ProjectedTyped.Execution.Gkr.Both.printed",
    "ProjectedTyped.Execution.Form.Played.written",
    "ProjectedTyped.Execution.Packed.Complete.early_length",
    "ProjectedTyped.Execution.Packed.print_skip",
    "ProjectedTyped.Execution.Packed.print_prime",
    "ProjectedTyped.Execution.Packed.print_turns",
    "ProjectedTyped.Execution.Packed.print_packet",
    "ProjectedTyped.Execution.Packed.late_printed",
    "ProjectedTyped.Execution.Packed.DirectAt.printed",
    "ProjectedTyped.Execution.Packed.print_trials",
    "ProjectedTyped.Execution.Packed.FoldAt.first",
    "ProjectedTyped.Execution.Packed.FoldAt.trials",
    "ProjectedTyped.Execution.Packed.key_printed",
    "ProjectedTyped.Execution.Packed.gate_printed",
    "ProjectedTyped.Execution.Form.Played.products",
    "ProjectedTyped.Execution.Form.Played.published",
    "ProjectedTyped.Execution.Packed.Streams.covers",
    "ProjectedTyped.Execution.Packed.Streams.placed",
    "ProjectedTyped.Execution.Gkr.Invoked.stage",
    "ProjectedTyped.Execution.Packed.DirectCalls.replay",
    "ProjectedTyped.Execution.Packed.SharedCalls.replay",
    "ProjectedTyped.Execution.Packed.FoldCalls.single",
    "ProjectedTyped.Execution.Packed.FoldCalls.six",
    "ProjectedTyped.Execution.Packed.point_read",
    "ProjectedTyped.Execution.Packed.EndCalls.replay",
    "ProjectedTyped.Execution.Packed.InputCalls.replay",
    "ProjectedTyped.Execution.Packed.ExtractCalls.replay",
    "ProjectedTyped.Execution.Packed.SwitchCalls.replay",
    "ProjectedTyped.Execution.Packed.SharedSwitch.replay",
    "ProjectedTyped.Execution.Packed.CyclicCalls.replay",
    "ProjectedTyped.Execution.Packed.MonoCalls.replay",
    "ProjectedTyped.Execution.Packed.GateCalls.replay",
    "ProjectedTyped.Execution.Packed.BatchGate.replay",
    "ProjectedTyped.Execution.Packed.PrefixCheck.replay",
    "ProjectedTyped.Execution.Packed.FinishCalls.replay",
    "ProjectedTyped.Execution.Packed.PrefixCalls.replay",
    "ProjectedTyped.Execution.Form.Positions.placed",
    "ProjectedTyped.Execution.Form.Methods.played",
    "ProjectedTyped.Execution.Packed.Called.replayed",
    "ProjectedTyped.Execution.MethodPlayback.playback",
    "ProjectedTyped.Execution.Experiment.Executed.replayed",
    "ProjectedTyped.Execution.Experiment.pq128_of_methods",
    "ProjectedTyped.Execution.Experiment.pq128_service_methods",
    "ProjectedTyped.Execution.monitor_observed",
    "ProjectedTyped.Execution.Experiment.of_labels", "ProjectedTyped.Execution.Experiment.of_capped",
    "ProjectedTyped.Execution.ValuesAt.capped",
    "ProjectedTyped.Execution.Experiment.PrefixChecked.checked",
    "ProjectedTyped.Execution.Experiment.pq128_of_prefix",
    "ProjectedTyped.Execution.Experiment.pq128_service_prefix",
    "ProjectedTyped.Execution.Gkr.first_attempt",
    "ProjectedTyped.Execution.Gkr.initial_requests",
    "ProjectedTyped.Execution.Gkr.Methods.counted",
    "ProjectedTyped.Execution.Gkr.Invoked.counted",
    "ProjectedTyped.Execution.Packed.GateCalls.within",
    "ProjectedTyped.Execution.Packed.BatchGate.within",
    "ProjectedTyped.Execution.Packed.PrefixAt.within",
    "ProjectedTyped.Execution.Packed.SwitchCalls.within",
    "ProjectedTyped.Execution.Packed.SharedSwitch.within",
    "ProjectedTyped.Execution.Form.Ordered.placed",
    "ProjectedTyped.Execution.InOrder.guarded",
    "ProjectedTyped.Execution.Experiment.OrderChecked.checked",
    "ProjectedTyped.Execution.Experiment.pq128_of_order",
    "ProjectedTyped.Execution.Experiment.pq128_service_order",
    "ProjectedTyped.Execution.four_reads",
    "ProjectedTyped.Execution.parameter_return",
    "ProjectedTyped.Execution.digit_result",
    "ProjectedTyped.Execution.key_size_return",
    "ProjectedTyped.Execution.mode_result",
    "ProjectedTyped.Execution.StaticStep.helper",
    "ProjectedTyped.Execution.StaticStep.valid",
    "ProjectedTyped.Execution.returned_some",
    "ProjectedTyped.Execution.unwrapped_some",
    "ProjectedTyped.Execution.scanned_some",
    "ProjectedTyped.Execution.primitive_of_helper",
    "ProjectedTyped.Execution.Offer.valid",
    "ProjectedTyped.Execution.gate_rows_injective",
    "ProjectedTyped.Execution.statement_rows_injective",
    "ProjectedTyped.Execution.key_oracle_injective",
    "ProjectedTyped.Execution.scheduled_roots_injective",
    "ProjectedTyped.Execution.wrapped_item_injective",
    "ProjectedTyped.Execution.roster_inputs_injective",
    "ProjectedTyped.Execution.nested_roots_injective",
    "ProjectedTyped.Execution.Offer.fields",
    "ProjectedTyped.Execution.slice_vals",
    "ProjectedTyped.Execution.Offer.key_injective",
    "ProjectedTyped.Execution.Offer.read_iff",
    "ProjectedTyped.Execution.fixedStep_label",
    "ProjectedTyped.Execution.applyStep_ok",
    "ProjectedTyped.Execution.lifted_exact",
    "ProjectedTyped.Execution.translated_layout",
    "ProjectedTyped.Execution.layout_on_rotation",
    "ProjectedTyped.Execution.layout_on_switch",
    "ProjectedTyped.Execution.fixed_symbols",
    "ProjectedTyped.Execution.fixed_labels",
    "ProjectedTyped.Execution.FrameData.sound",
    "ProjectedTyped.Execution.FramesAt.values",
    "ProjectedTyped.Execution.Experiment.FrameChecked.ordered",
    "ProjectedTyped.Execution.Experiment.pq128_of_frames",
    "ProjectedTyped.Execution.Experiment.pq128_service_frames",
    "ProjectedTyped.Execution.adaptedRows_eq",
    "ProjectedTyped.Execution.submittedCall_eq",
    "ProjectedTyped.Execution.Derived.transport",
    "ProjectedTyped.Execution.Packed.SwitchCalls.transport",
    "ProjectedTyped.Execution.Form.Ordered.transport",
    "ProjectedTyped.Execution.Readback.Matches.unique",
    "ProjectedTyped.Execution.readback_iff",
    "ProjectedTyped.Execution.readback_eq",
    "ProjectedTyped.Execution.ValuesAt.opened",
    "ProjectedTyped.Execution.FramesAt.readable",
    "ProjectedTyped.Execution.FromLog.fits",
    "ProjectedTyped.Execution.FromLog.inOrder",
    "ProjectedTyped.Execution.ValuesAt.fromLog",
    "ProjectedTyped.Execution.Experiment.LogChecked.frames",
    "ProjectedTyped.Execution.Experiment.FrameChecked.logs",
    "ProjectedTyped.Execution.Experiment.logChecked_iff",
    "ProjectedTyped.Execution.Experiment.pq128_of_log",
    "ProjectedTyped.Execution.Experiment.pq128_service_log",
    "ProjectedTyped.Execution.returns_iff",
    "ProjectedTyped.Execution.checkAt_iff",
    "ProjectedTyped.Execution.checkAt_same",
    "ProjectedTyped.Execution.Experiment.runChecked_iff",
    "ProjectedTyped.Execution.Experiment.pq128_of_run",
    "ProjectedTyped.Execution.Experiment.pq128_service_run",
    "ProjectedTyped.Execution.Built.roots",
    "ProjectedTyped.Execution.PublicData.claim",
    "ProjectedTyped.Execution.balanced",
    "ProjectedTyped.Execution.Readback.Ready.review",
    "ProjectedTyped.Execution.PublicLog.review",
    "ProjectedTyped.Execution.Device.canonical",
    "ProjectedTyped.Execution.Device.Canonical.computed",
    "ProjectedTyped.Execution.Experiment.PublicChecked.checked",
    "ProjectedTyped.Execution.Experiment.pq128_of_ports",
    "ProjectedTyped.Execution.Experiment.pq128_service_ports",
    "ProjectedTyped.Execution.inputs_at",
    "ProjectedTyped.Execution.ValuesAt.publicLog",
    "ProjectedTyped.Execution.Experiment.RunChecked.publicChecked",
    "ProjectedTyped.Execution.converted_data",
    "ProjectedTyped.Execution.prepared_inputs",
    "ProjectedTyped.Execution.present_gate",
    "ProjectedTyped.Execution.gates_nonempty",
    "ProjectedTyped.Execution.Built.inputs",
    "ProjectedTyped.Execution.Packed.ExtractCalls.width",
    "ProjectedTyped.Execution.Packed.SwitchCalls.switchData",
    "ProjectedTyped.Execution.Packed.SharedSwitch.switchData",
    "ProjectedTyped.Execution.Form.positive",
    "ProjectedTyped.Execution.Form.Ordered.switchData",
    "ProjectedTyped.Execution.Form.Ordered.widths",
    "ProjectedTyped.Execution.Form.Ordered.inputs",
    "ProjectedTyped.Execution.gateValue_eq",
    "ProjectedTyped.Execution.Built.assemble_eq",
    "ProjectedTyped.Execution.submittedHeader_built",
    "ProjectedTyped.Execution.stored_protocol",
    "ProjectedTyped.Execution.protocol_word",
    "ProjectedTyped.Execution.counted_ports",
    "ProjectedTyped.Execution.paired_ports",
    "ProjectedTyped.Execution.Widths.enough",
    "ProjectedTyped.Execution.markers_of_header",
    "ProjectedTyped.Execution.Markers.header",
    "ProjectedTyped.Execution.PublicLog.registers",
    "ProjectedTyped.Execution.RegisterLog.publicLog",
    "ProjectedTyped.Execution.registers_iff",
    "ProjectedTyped.Execution.Experiment.registerChecked_iff",
    "ProjectedTyped.Execution.Experiment.pq128_of_registers",
    "ProjectedTyped.Execution.Experiment.pq128_service_registers",
    "ProjectedTyped.Execution.stored_identifier",
    "ProjectedTyped.Execution.id_relocated",
    "ProjectedTyped.Execution.setup_identifier",
    "ProjectedTyped.Execution.submitted_identifier",
    "ProjectedTyped.Execution.stored_declaration",
    "ProjectedTyped.Execution.wired_gate_count",
    "ProjectedTyped.Execution.submitted_sizes",
    "ProjectedTyped.Execution.verified_markers",
    "ProjectedTyped.Execution.Experiment.portsChecked_iff",
    "ProjectedTyped.Execution.Experiment.pq128_of_checks",
    "ProjectedTyped.Execution.Experiment.pq128_service_checks",
    "ProjectedTyped.Execution.typed_value",
    "ProjectedTyped.Execution.unmarshal",
    "ProjectedTyped.Execution.outputCells_inj",
    "ProjectedTyped.Execution.statementCells_inj",
    "ProjectedTyped.Execution.slice_size",
    "ProjectedTyped.Execution.convert_length",
    "ProjectedTyped.Execution.resolve_size",
    "ProjectedTyped.Execution.statement_size",
    "ProjectedTyped.Execution.nand_size",
    "ProjectedTyped.Execution.resolving_rows",
    "ProjectedTyped.Execution.converting_rows",
    "ProjectedTyped.Execution.resolve_stored",
    "ProjectedTyped.Execution.load_element",
    "ProjectedTyped.Execution.WireArgs.Stored.output",
    "ProjectedTyped.Execution.WireArgs.Stored.ciphertext",
    "ProjectedTyped.Execution.load_mask",
    "ProjectedTyped.Execution.WireArgs.Stored.statement",
    "ProjectedTyped.Execution.resolved_contents",
    "ProjectedTyped.Execution.wire_roundtrip",
    "ProjectedTyped.Execution.statements_roundtrip",
    "ProjectedTyped.Execution.nand_roundtrip",
    "ProjectedTyped.Execution.converted_contents",
    "ProjectedTyped.Execution.mapped_of_positions",
    "ProjectedTyped.Execution.statements_resolved",
    "ProjectedTyped.Execution.smallSlice_exact",
    "ProjectedTyped.Execution.rootSlice_exact",
    "ProjectedTyped.Execution.rootSpan_length",
    "ProjectedTyped.Execution.rootRow_exact",
    "ProjectedTyped.Execution.rootGrid_exact",
    "ProjectedTyped.Execution.parseColumn_exact",
    "ProjectedTyped.Execution.parsedColumns",
    "ProjectedTyped.Execution.keySlice_exact",
    "ProjectedTyped.Execution.keyColumnsAt_exact",
    "ProjectedTyped.Execution.directRootsAt_exact",
    "ProjectedTyped.Execution.batchRefsAt_exact",
    "ProjectedTyped.Execution.batchRootsAt_exact",
    "ProjectedTyped.Execution.column_frame",
    "ProjectedTyped.Execution.direct_frame",
    "ProjectedTyped.Execution.batch_frame",
    "ProjectedTyped.Execution.role_collection",
    "ProjectedTyped.Execution.root_frames",
    "ProjectedTyped.Execution.collects_roots",
    "ProjectedTyped.Execution.submitted_collections",
    "ProjectedTyped.Execution.proof_cells_unique",
    "ProjectedTyped.Execution.proof_cells_project",
    "ProjectedTyped.Execution.opening_valid",
    "ProjectedTyped.Execution.opening_record",
    "ProjectedTyped.Execution.opening_projected",
    "ProjectedTyped.Execution.physical_opening_iff",
    "ProjectedTyped.Execution.submitted_payload",
    "ProjectedTyped.Execution.stored_root",
    "ProjectedTyped.Execution.ReadAt.exact",
    "ProjectedTyped.Execution.ReadAt.opening",
    "ProjectedTyped.Execution.physical_read",
    "ProjectedTyped.Execution.register_replies",
    "ProjectedTyped.Execution.physical_checks_iff",
    "ProjectedTyped.Execution.Experiment.cellsChecked_iff",
    "ProjectedTyped.Execution.Experiment.pq128_of_cells",
    "ProjectedTyped.Execution.Experiment.pq128_service_cells",
    "ProjectedTyped.Execution.ReadAt.located",
    "ProjectedTyped.Execution.ReadAt.switch_plain",
    "ProjectedTyped.Execution.ReadAt.collected",
    "ProjectedTyped.Execution.stored_vector",
    "ProjectedTyped.Execution.stored_index",
    "ProjectedTyped.Execution.stored_residue",
    "ProjectedTyped.Execution.stored_optional",
    "ProjectedTyped.Execution.stored_matrix",
    "ProjectedTyped.Execution.stored_pair",
    "ProjectedTyped.Execution.stored_claim",
    "ProjectedTyped.Execution.stored_layout",
    "ProjectedTyped.Execution.schedule_roots_inj",
    "ProjectedTyped.Execution.schedule_stages_inj",
    "ProjectedTyped.Execution.schedule_layouts_inj",
    "ProjectedTyped.Execution.schedule_inputs",
    "ProjectedTyped.Execution.schedule_same",
    "ProjectedTyped.Execution.read_flag",
    "ProjectedTyped.Execution.put_flag",
    "ProjectedTyped.Execution.schedule_parse",
    "ProjectedTyped.Execution.schedule_original",
    "ProjectedTyped.Execution.schedule_data",
    "ProjectedTyped.Execution.schedule_result",
    "ProjectedTyped.Execution.schedule_executed",
    "ProjectedTyped.Execution.schedule_method",
    "ProjectedTyped.Execution.schedule_reply",
    "ProjectedTyped.Execution.schedule_succeeds",
    "ProjectedTyped.Execution.schedule_handlers",
    "ProjectedTyped.Execution.ReadAt.vectors",
    "ProjectedTyped.Execution.schedule_refs_injective",
    "ProjectedTyped.Execution.checked_schedule_call",
    "ProjectedTyped.Execution.actual_schedule_at",
    "ProjectedTyped.Execution.ScheduleArgs.fixed",
    "ProjectedTyped.Execution.BorrowedRoots.scheduled",
    "ProjectedTyped.Execution.ReadAt.scheduled",
    "ProjectedTyped.Execution.geometry_rows",
    "ProjectedTyped.Execution.query_rows",
    "ProjectedTyped.Execution.single_source",
    "ProjectedTyped.Execution.batch_source",
    "ProjectedTyped.Execution.batch_switch_source",
    "ProjectedTyped.Execution.switch_source",
    "ProjectedTyped.Execution.pure_collectors",
    "ProjectedTyped.Execution.ReadAt.switch_list",
    "ProjectedTyped.Execution.rotation_source",
    "ProjectedTyped.Execution.rotation_list",
    "ProjectedTyped.Execution.layout_handlers",
    "ProjectedTyped.Execution.ReadAt.rotation_list",
    "ProjectedTyped.Execution.port_stage_log",
    "ProjectedTyped.Execution.ReadAt.stage_log",
    "ProjectedTyped.Execution.claim_leading",
    "ProjectedTyped.Execution.registry_table",
    "ProjectedTyped.Execution.registry_switch_table",
    "ProjectedTyped.Execution.switch_census",
    "ProjectedTyped.Execution.switch_offset",
    "ProjectedTyped.Execution.key_handlers",
    "ProjectedTyped.Execution.dimensions_of_request",
    "ProjectedTyped.Execution.switch_site",
    "ProjectedTyped.Execution.StageLog.offset",
    "ProjectedTyped.Execution.key_origin",
    "ProjectedTyped.Execution.Domain.switch_site",
    "ProjectedTyped.Execution.ReadAt.offset",
    "ProjectedTyped.Execution.checked_rows",
    "ProjectedTyped.Execution.public_rows",
    "ProjectedTyped.Execution.rotation_origin",
    "ProjectedTyped.Execution.ReadAt.lifted",
    "ProjectedTyped.Execution.header_and_order_iff",
    "ProjectedTyped.Execution.Experiment.headerOrdered_iff",
    "ProjectedTyped.Execution.Experiment.pq128_of_header_order",
    "ProjectedTyped.Execution.Experiment.pq128_service_header_order",
    "ProjectedTyped.Execution.loan_handlers",
    "ProjectedTyped.Execution.direct_count",
    "ProjectedTyped.Execution.packet_loans",
    "ProjectedTyped.Execution.PublicRoots.nil",
    "ProjectedTyped.Execution.PublicRoots.single",
    "ProjectedTyped.Execution.PublicRoots.append",
    "ProjectedTyped.Execution.PublicRoots.port",
    "ProjectedTyped.Execution.entire_slice",
    "ProjectedTyped.Execution.span_public",
    "ProjectedTyped.Execution.span_roots",
    "ProjectedTyped.Execution.grid_roots",
    "ProjectedTyped.Execution.PublicGrid.at_row",
    "ProjectedTyped.Execution.commitment_cell",
    "ProjectedTyped.Execution.vector_cell",
    "ProjectedTyped.Execution.grid_cell",
    "ProjectedTyped.Execution.packet_address",
    "ProjectedTyped.Execution.PacketCell.digit_rows",
    "ProjectedTyped.Execution.PacketCell.carry_rows",
    "ProjectedTyped.Execution.full_view_eq",
    "ProjectedTyped.Execution.full_roots",
    "ProjectedTyped.Execution.full_grid",
    "ProjectedTyped.Execution.full_columns",
    "ProjectedTyped.Execution.PacketCell.initial_one",
    "ProjectedTyped.Execution.PacketCell.initial_many",
    "ProjectedTyped.Execution.direct_initial",
    "ProjectedTyped.Execution.direct_digest_order",
    "ProjectedTyped.Execution.PublicRoots.index",
    "ProjectedTyped.Execution.PublicRoots.blocks",
    "ProjectedTyped.Execution.batch_blocks",
    "ProjectedTyped.Execution.no_initial",
    "ProjectedTyped.Execution.batch_initial",
    "ProjectedTyped.Execution.batch_digest_order",
    "ProjectedTyped.Execution.digit_count",
    "ProjectedTyped.Execution.session_digits",
    "ProjectedTyped.Execution.session_initial",
    "ProjectedTyped.Execution.session_carries",
    "ProjectedTyped.Execution.flatten_range",
    "ProjectedTyped.Execution.session_many",
    "ProjectedTyped.Execution.first_width",
    "ProjectedTyped.Execution.session_tail",
    "ProjectedTyped.Execution.session_one_initial",
    "ProjectedTyped.Execution.session_direct",
    "ProjectedTyped.Execution.assembled_digests",
    "ProjectedTyped.Execution.submitted_digests",
    "ProjectedTyped.Execution.RootSource.receipt",
    "ProjectedTyped.Execution.CollectedAt.public",
    "ProjectedTyped.Execution.listed_digests",
    "ProjectedTyped.Execution.ReadAt.roots",
    "ProjectedTyped.Execution.column_method",
    "ProjectedTyped.Execution.column_inj",
    "ProjectedTyped.Execution.local_columns",
    "ProjectedTyped.Execution.Runtime.bank_start",
    "ProjectedTyped.Execution.oracle_handlers",
    "ProjectedTyped.Execution.submitted_columns",
    "ProjectedTyped.Execution.header_order_of_reads",
    "ProjectedTyped.Execution.Experiment.TracesChecked.header_order",
    "ProjectedTyped.Execution.Experiment.pq128_of_traces",
    "ProjectedTyped.Execution.Experiment.pq128_service_traces",
    "ProjectedTyped.Execution.ReadAt.recorded_roles",
    "ProjectedTyped.Execution.RoleChecks.fused",
    "ProjectedTyped.Execution.RoleChecks.prefix",
    "ProjectedTyped.Execution.RoleChecks.switch",
    "ProjectedTyped.Execution.SingleRotation.finish",
    "ProjectedTyped.Execution.SingleSwitch.finish",
    "ProjectedTyped.Execution.Form.LocalCalls.ordered",
    "ProjectedTyped.Execution.RoleAt.fields",
    "ProjectedTyped.Execution.CallsAt.ordered",
    "ProjectedTyped.Execution.Experiment.LocalChecked.traces",
    "ProjectedTyped.Execution.Experiment.pq128_of_local",
    "ProjectedTyped.Execution.Experiment.pq128_service_local",
    "ProjectedTyped.Execution.visitor_source",
    "ProjectedTyped.Execution.RoleAt.rotation_frames",
    "ProjectedTyped.Execution.RoleAt.switch_frames",
    "ProjectedTyped.Execution.GateLog.obtain_at",
    "ProjectedTyped.Execution.GateLog.At.order",
    "ProjectedTyped.Execution.RotationPrint.finish",
    "ProjectedTyped.Execution.SwitchPrint.finish",
    "ProjectedTyped.Execution.RotationPrint.single",
    "ProjectedTyped.Execution.SwitchPrint.single",
    "ProjectedTyped.Execution.Form.IndexedCalls.local_calls",
    "ProjectedTyped.Execution.IndexedAt.local_calls",
    "ProjectedTyped.Execution.Experiment.IndexedChecked.local_checked",
    "ProjectedTyped.Execution.Experiment.pq128_of_indexed",
    "ProjectedTyped.Execution.Experiment.pq128_service_indexed",
    "ProjectedTyped.Execution.Packed.prime_marks",
    "ProjectedTyped.Execution.Packed.called_marks",
    "ProjectedTyped.Execution.Packed.coordinate_marks",
    "ProjectedTyped.Execution.Packed.point_marks",
    "ProjectedTyped.Execution.Packed.copy_cons",
    "ProjectedTyped.Execution.Packed.packet_form",
    "ProjectedTyped.Execution.Packed.round_marks",
    "ProjectedTyped.Execution.Packed.note_marks",
    "ProjectedTyped.Execution.Packed.packet_marks",
    "ProjectedTyped.Execution.Packed.fold_pushes",
    "ProjectedTyped.Execution.Packed.fold_count",
    "ProjectedTyped.Execution.Packed.row_marks",
    "ProjectedTyped.Execution.Packed.fold_marks",
    "ProjectedTyped.Execution.Packed.Relation.calls",
    "ProjectedTyped.Execution.Packed.FoldedRelation.calls",
    "ProjectedTyped.Execution.Padded.located",
    "ProjectedTyped.Execution.Padded.visible",
    "ProjectedTyped.Execution.Packed.EndAt.calls",
    "ProjectedTyped.Execution.Packed.CyclicFrame.calls",
    "ProjectedTyped.Execution.Packed.InputFrame.calls",
    "ProjectedTyped.Execution.Packed.GateFrame.calls",
    "ProjectedTyped.Execution.Packed.BatchFrame.calls",
    "ProjectedTyped.Execution.Packed.SwitchFrame.calls",
    "ProjectedTyped.Execution.Packed.SharedFrame.calls",
    "ProjectedTyped.Execution.Packed.PrefixReader.calls",
    "ProjectedTyped.Execution.Packed.FinalReader.calls",
    "ProjectedTyped.Execution.Packed.PrefixFrames.calls",
    "ProjectedTyped.Execution.ReaderLog.Order.rotation",
    "ProjectedTyped.Execution.ReaderLog.Padding.switch",
    "ProjectedTyped.Execution.ReaderLog.Order.one_digits",
    "ProjectedTyped.Execution.RoleBinding.check",
    "ProjectedTyped.Execution.Bindings.checked",
    "ProjectedTyped.Execution.PrefixApi.general",
    "ProjectedTyped.Execution.Form.Readers.indexed",
    "ProjectedTyped.Execution.GateLog.At.extend",
    "ProjectedTyped.Execution.ReaderLog.At.order",
    "ProjectedTyped.Execution.ReadersAt.indexed",
    "ProjectedTyped.Execution.Experiment.ReadersChecked.indexed",
    "ProjectedTyped.Execution.Experiment.pq128_of_readers",
    "ProjectedTyped.Execution.Experiment.pq128_service_readers",
    "ProjectedTyped.Execution.Boundaries.bindings",
    "ProjectedTyped.Execution.ReaderInputs.readers",
    "ProjectedTyped.Execution.LookupAt.roles",
    "ProjectedTyped.Execution.LookupAt.body",
    "ProjectedTyped.Execution.LookupAt.methods",
    "ProjectedTyped.Execution.InputsAt.readers",
    "ProjectedTyped.Execution.Experiment.InputsChecked.readers",
    "ProjectedTyped.Execution.Experiment.pq128_of_inputs",
    "ProjectedTyped.Execution.Experiment.pq128_service_inputs",
    "ProjectedTyped.Execution.initial_primary",
    "ProjectedTyped.Execution.initial_secondary",
    "ProjectedTyped.Execution.profile_header",
    "ProjectedTyped.Execution.action_source",
    "ProjectedTyped.Execution.submitted_route",
    "ProjectedTyped.Execution.ReaderLog.obtain_clean",
    "ProjectedTyped.Execution.ActionsAt.ordered",
    "ProjectedTyped.Execution.Experiment.ActionsChecked.traces",
    "ProjectedTyped.Execution.Experiment.pq128_of_actions",
    "ProjectedTyped.Execution.Experiment.pq128_service_actions",
    "ProjectedTyped.Execution.Gkr.matrix_bytes",
    "ProjectedTyped.Execution.Gkr.matrix_stored",
    "ProjectedTyped.Execution.Gkr.submitted_matrix",
    "ProjectedTyped.Execution.linked_handlers",
    "ProjectedTyped.Execution.RoleAt.published",
    "ProjectedTyped.Execution.LinksAt.ordered",
    "ProjectedTyped.Execution.Experiment.LinksChecked.traces",
    "ProjectedTyped.Execution.Experiment.pq128_of_links",
    "ProjectedTyped.Execution.Experiment.pq128_service_links",
    "ProjectedTyped.Execution.Gkr.ordinal_request",
    "ProjectedTyped.Execution.Gkr.ordinal_listing",
    "ProjectedTyped.Execution.Gkr.rotation_output",
    "ProjectedTyped.Execution.Gkr.switching_output",
    "ProjectedTyped.Execution.Gkr.ordinal_size",
    "ProjectedTyped.Execution.Gkr.stacked_size",
    "ProjectedTyped.Execution.Gkr.canonical_widths",
    "ProjectedTyped.Execution.switch_setup",
    "ProjectedTyped.Execution.switch_release_digits",
    "ProjectedTyped.Execution.stack_plan",
    "ProjectedTyped.Execution.LookupAt.budget",
    "ProjectedTyped.Execution.BudgetAt.with_costs",
    "ProjectedTyped.Execution.Experiment.BudgetChecked.linked",
    "ProjectedTyped.Execution.Experiment.pq128_of_budget",
    "ProjectedTyped.Execution.Experiment.pq128_service_budget",
    "ProjectedTyped.Execution.initial_fixed",
    "ProjectedTyped.Execution.initial_clean",
    "ProjectedTyped.Execution.initial_handlers",
    "ProjectedTyped.Execution.header_handlers",
    "ProjectedTyped.Execution.Domain.title",
    "ProjectedTyped.Execution.LookupAt.header",
    "ProjectedTyped.Execution.HeadersAt.budget",
    "ProjectedTyped.Execution.Experiment.HeadersChecked.budget",
    "ProjectedTyped.Execution.Experiment.pq128_of_headers",
    "ProjectedTyped.Execution.Experiment.pq128_service_headers",
    "ProjectedTyped.Execution.Form.Operands.switchData",
    "ProjectedTyped.Execution.Form.Operands.widths",
    "ProjectedTyped.Execution.Form.Operands.inputs",
    "ProjectedTyped.Execution.endpoint_at",
    "ProjectedTyped.Execution.endpoint_rows",
    "ProjectedTyped.Execution.header_rows",
    "ProjectedTyped.Execution.submitted_collected",
    "ProjectedTyped.Execution.assembled_wire",
    "ProjectedTyped.Execution.submitted_wire",
    "ProjectedTyped.Execution.same_width",
    "ProjectedTyped.Execution.nand_widths",
    "ProjectedTyped.Execution.general_widths",
    "ProjectedTyped.Execution.Packed.Prepared.dimensions",
    "ProjectedTyped.Execution.Packed.PrefixFront.shapes",
    "ProjectedTyped.Execution.Form.Operands.gate_shapes",
    "ProjectedTyped.Execution.TupleLoads.encoded",
    "ProjectedTyped.Execution.TuplesAt.budget",
    "ProjectedTyped.Execution.Experiment.TuplesChecked.budget",
    "ProjectedTyped.Execution.Experiment.pq128_of_tuples",
    "ProjectedTyped.Execution.Experiment.pq128_service_tuples",
    "ProjectedTyped.Execution.endpoint_stored",
    "ProjectedTyped.Execution.endpoints_stored",
    "ProjectedTyped.Execution.PacketCell.endpoints",
    "ProjectedTyped.Execution.submitted_packet",
    "ProjectedTyped.Execution.setup_cell",
    "ProjectedTyped.Execution.switch_cell",
    "ProjectedTyped.Execution.Runtime.header_setup",
    "ProjectedTyped.Execution.StagedFields.loads",
    "ProjectedTyped.Execution.FieldsAt.tuples",
    "ProjectedTyped.Execution.Experiment.FieldsChecked.tuples",
    "ProjectedTyped.Execution.Experiment.pq128_of_fields",
    "ProjectedTyped.Execution.Experiment.pq128_service_fields",
    "ProjectedTyped.Execution.context_bytes",
    "ProjectedTyped.Execution.submitted_ids",
    "ProjectedTyped.Execution.stamp_handlers",
    "ProjectedTyped.Execution.Normalized.staged",
    "ProjectedTyped.Execution.NormalizedAt.fields",
    "ProjectedTyped.Execution.Experiment.NormalizedChecked.fields",
    "ProjectedTyped.Execution.Experiment.pq128_of_normal",
    "ProjectedTyped.Execution.Experiment.pq128_service_normal",
    "ProjectedTyped.Execution.stored_mask",
    "ProjectedTyped.Execution.nand_owned",
    "ProjectedTyped.Execution.general_owned",
    "ProjectedTyped.Execution.GateShapes.statement_at",
    "ProjectedTyped.Execution.GateShapes.batch_statements",
    "ProjectedTyped.Execution.GateShapes.general_statements",
    "ProjectedTyped.Execution.GateShapes.direct_statement",
    "ProjectedTyped.Execution.GateShapes.general_list",
    "ProjectedTyped.Execution.GateShapes.input_rows",
    "ProjectedTyped.Execution.GateShapes.roster",
    "ProjectedTyped.Execution.stable_contents",
    "ProjectedTyped.Execution.stable_general",
    "ProjectedTyped.Execution.stable_nands",
    "ProjectedTyped.Execution.stable_generals",
    "ProjectedTyped.Execution.own_nands",
    "ProjectedTyped.Execution.load_nands",
    "ProjectedTyped.Execution.typed_nand_slice",
    "ProjectedTyped.Execution.translated_nand",
    "ProjectedTyped.Execution.loaded_program",
    "ProjectedTyped.Execution.translated_wired",
    "ProjectedTyped.Execution.wire_relocated",
    "ProjectedTyped.Execution.pair_relocated",
    "ProjectedTyped.Execution.program_relocated",
    "ProjectedTyped.Execution.output_vector",
    "ProjectedTyped.Execution.wired_frame",
    "ProjectedTyped.Execution.Runtime.prepared_gates",
    "ProjectedTyped.Execution.gather_handlers",
    "ProjectedTyped.Execution.rotation_fields",
    "ProjectedTyped.Execution.SwitchFieldsAt.normalized",
    "ProjectedTyped.Execution.Experiment.SwitchFieldsChecked.normalized",
    "ProjectedTyped.Execution.Experiment.pq128_of_gate_fields",
    "ProjectedTyped.Execution.Experiment.pq128_service_gate_fields",
    "ProjectedTyped.Execution.stable_words",
    "ProjectedTyped.Execution.stable_mask",
    "ProjectedTyped.Execution.stable_column",
    "ProjectedTyped.Execution.submitted_cipher",
    "ProjectedTyped.Execution.cipher_handlers",
    "ProjectedTyped.Execution.submitted_cipher_source",
    "ProjectedTyped.Execution.switch_fields",
    "ProjectedTyped.Execution.Experiment.OperandReads.fields",
    "ProjectedTyped.Execution.Experiment.pq128_of_operands",
    "ProjectedTyped.Execution.Experiment.pq128_service_operands",
    "ProjectedTyped.Execution.linkCell_injective",
    "ProjectedTyped.Execution.columnVec_injective",
    "ProjectedTyped.Execution.columnGrid_injective",
    "ProjectedTyped.Execution.tableCell_injective",
    "ProjectedTyped.Execution.tableGrid_injective",
    "ProjectedTyped.Execution.endpoint_raw",
    "ProjectedTyped.Execution.tableReply_success",
    "ProjectedTyped.Execution.constructed_table",
    "ProjectedTyped.Execution.direct_built",
    "ProjectedTyped.Execution.batch_built",
    "ProjectedTyped.Execution.direct_prepared",
    "ProjectedTyped.Execution.copy_column",
    "ProjectedTyped.Execution.batch_identity",
    "ProjectedTyped.Execution.batch_prepared",
    "ProjectedTyped.Execution.TableAt.width",
    "ProjectedTyped.Execution.direct_input_at",
    "ProjectedTyped.Execution.batch_input_at",
    "ProjectedTyped.Execution.TableRows.widths",
    "ProjectedTyped.Execution.submitted_tables",
    "ProjectedTyped.Execution.LookupAt.switch_tuple",
    "ProjectedTyped.Execution.LookupAt.table_visit",
    "ProjectedTyped.Execution.eval_grid_stored",
    "ProjectedTyped.Execution.submitted_digits",
    "ProjectedTyped.Execution.pointMatrix_injective",
    "ProjectedTyped.Execution.pointCell_injective",
    "ProjectedTyped.Execution.pointVec_injective",
    "ProjectedTyped.Execution.pointGrid_injective",
    "ProjectedTyped.Execution.digitGrid_injective",
    "ProjectedTyped.Execution.stored_evals",
    "ProjectedTyped.Execution.stored_digit_grid",
    "ProjectedTyped.Execution.inputDecision_passed",
    "ProjectedTyped.Execution.direct_input_test",
    "ProjectedTyped.Execution.batch_input_test",
    "ProjectedTyped.Execution.QueryCellAt.unique",
    "ProjectedTyped.Execution.TableAt.single_check",
    "ProjectedTyped.Execution.TableAt.batch_check",
    "ProjectedTyped.Execution.TableRows.checked",
    "ProjectedTyped.Execution.submitted_checks",
    "ProjectedTyped.Execution.digit_handlers",
    "ProjectedTyped.Execution.ReadAt.digit_site",
    "ProjectedTyped.Execution.ReadAt.checked_digits",
    "ProjectedTyped.Execution.typed_digit_length",
    "ProjectedTyped.Execution.typed_grid_lengths",
    "ProjectedTyped.Execution.typed_digit_counts",
    "ProjectedTyped.Execution.stored_extractions",
    "ProjectedTyped.Execution.submitted_extractions",
    "ProjectedTyped.Execution.count_handlers",
    "ProjectedTyped.Execution.ReadAt.switch_lengths",
    "ProjectedTyped.Execution.CheckedSwitch.at_gate",
    "ProjectedTyped.Execution.ReadAt.checked_switch",
    "ProjectedTyped.Execution.Packed.InputDraw.frame",
    "ProjectedTyped.Execution.Packed.SwitchUse.frame",
    "ProjectedTyped.Execution.Packed.SwitchUse.shared",
    "ProjectedTyped.Execution.Form.Remaining.shapes",
    "ProjectedTyped.Execution.Form.Remaining.operands",
    "ProjectedTyped.Execution.CheckedSwitch.completes",
    "ProjectedTyped.Execution.PartialReads.close",
    "ProjectedTyped.Execution.DigitReads.operands",
    "ProjectedTyped.Execution.Experiment.DigitUses.operands",
    "ProjectedTyped.Execution.Experiment.pq128_of_digit_uses",
    "ProjectedTyped.Execution.Experiment.pq128_service_digits",
    "ProjectedTyped.Execution.pair_outcome",
    "ProjectedTyped.Execution.translated_pair",
    "ProjectedTyped.Execution.prime_answer",
    "ProjectedTyped.Execution.typed_coordinates",
    "ProjectedTyped.Execution.coordinates_loop",
    "ProjectedTyped.Execution.coordinates_point",
    "ProjectedTyped.Execution.point_relocated",
    "ProjectedTyped.Execution.replay_returned_point",
    "ProjectedTyped.Execution.replay_point_cell",
    "ProjectedTyped.Execution.point_frame",
    "ProjectedTyped.Execution.translated_pair_fixed",
    "ProjectedTyped.Execution.input_label",
    "ProjectedTyped.Execution.sampled_cell",
    "ProjectedTyped.Execution.query_handlers",
    "ProjectedTyped.Execution.submitted_geometry",
    "ProjectedTyped.Execution.submitted_query_source",
    "ProjectedTyped.Execution.QueryAtCheck.observed",
    "ProjectedTyped.Execution.ReadAt.query_checks",
    "ProjectedTyped.Execution.ReaderLog.At.sampled",
    "ProjectedTyped.Execution.CheckedQueries.frame",
    "ProjectedTyped.Execution.Form.Remaining.at_windows",
    "ProjectedTyped.Execution.Form.Remaining.queries",
    "ProjectedTyped.Execution.QueryReads.operands",
    "ProjectedTyped.Execution.query_loads",
    "ProjectedTyped.Execution.QueryReads.ordered",
    "ProjectedTyped.Execution.Experiment.QueryUses.traces",
    "ProjectedTyped.Execution.Experiment.pq128_of_query_uses",
    "ProjectedTyped.Execution.Experiment.pq128_service_queries",
    "ProjectedTyped.Execution.Packed.Stage.first_query",
    "ProjectedTyped.Execution.Packed.Stage.one_column",
    "ProjectedTyped.Execution.Packed.Stage.digit_copies",
    "ProjectedTyped.Execution.Packed.Stages.known_input",
    "ProjectedTyped.Execution.same_claim_list",
    "ProjectedTyped.Execution.same_claim_vector",
    "ProjectedTyped.Execution.claim_matrix",
    "ProjectedTyped.Execution.claim_pair",
    "ProjectedTyped.Execution.claim_raw",
    "ProjectedTyped.Execution.claim_words",
    "ProjectedTyped.Execution.claim_queries",
    "ProjectedTyped.Execution.claim_columns",
    "ProjectedTyped.Execution.claim_grid",
    "ProjectedTyped.Execution.claim_pair_cells",
    "ProjectedTyped.Execution.claim_data",
    "ProjectedTyped.Execution.claim_vector_injective",
    "ProjectedTyped.Execution.claim_grid_fixed",
    "ProjectedTyped.Execution.claim_queries_fixed",
    "ProjectedTyped.Execution.claim_data_fixed",
    "ProjectedTyped.Execution.claim_vector_fixed",
    "ProjectedTyped.Execution.claim_fields",
    "ProjectedTyped.Execution.claim_fields_lift",
    "ProjectedTyped.Execution.ReadAt.claims",
    "ProjectedTyped.Execution.callTyped_read",
    "ProjectedTyped.Execution.copied_pair",
    "ProjectedTyped.Execution.returned_registry",
    "ProjectedTyped.Execution.single_registry",
    "ProjectedTyped.Execution.single_input",
    "ProjectedTyped.Execution.input_group",
    "ProjectedTyped.Execution.output_group",
    "ProjectedTyped.Execution.input_slot",
    "ProjectedTyped.Execution.batch_registry",
    "ProjectedTyped.Execution.batch_input",
    "ProjectedTyped.Execution.claimMatrix_injective",
    "ProjectedTyped.Execution.claimPair_injective",
    "ProjectedTyped.Execution.claimQuery_injective",
    "ProjectedTyped.Execution.claimQueries_injective",
    "ProjectedTyped.Execution.query_point",
    "ProjectedTyped.Execution.grid_points",
    "ProjectedTyped.Execution.point_claim",
    "ProjectedTyped.Execution.claim_at",
    "ProjectedTyped.Execution.direct_claim",
    "ProjectedTyped.Execution.QueryCellAt.vector",
    "ProjectedTyped.Execution.batch_claim",
    "ProjectedTyped.Execution.registered_claim",
    "ProjectedTyped.Execution.StageLog.switch_slot",
    "ProjectedTyped.Execution.ReadAt.switch_stage",
    "ProjectedTyped.Execution.build_handlers",
    "ProjectedTyped.Execution.ReadAt.registered",
    "ProjectedTyped.Execution.Packed.OutputUse.queries",
    "ProjectedTyped.Execution.Form.Remaining.at_request",
    "ProjectedTyped.Execution.OutputReads.queries",
    "ProjectedTyped.Execution.Experiment.OutputUses.queries",
    "ProjectedTyped.Execution.Experiment.pq128_of_output_uses",
    "ProjectedTyped.Execution.Experiment.pq128_service_builders",
    "ProjectedTyped.Execution.checked_stage_count",
    "ProjectedTyped.Execution.StageLog.switch_count",
    "ProjectedTyped.Execution.Domain.switch_mode",
    "ProjectedTyped.Execution.ReadAt.claim_count",
    "ProjectedTyped.Execution.input_length",
    "ProjectedTyped.Execution.output_length",
    "ProjectedTyped.Execution.output_slot",
    "ProjectedTyped.Execution.both_groups",
    "ProjectedTyped.Execution.batch_output_slot",
    "ProjectedTyped.Execution.submitted_ends",
    "ProjectedTyped.Execution.end_value",
    "ProjectedTyped.Execution.batch_end_value",
    "ProjectedTyped.Execution.query_index",
    "ProjectedTyped.Execution.inputs_count",
    "ProjectedTyped.Execution.EndDataAt.point",
    "ProjectedTyped.Execution.direct_output_claim",
    "ProjectedTyped.Execution.batch_output_claim",
    "ProjectedTyped.Execution.registered_output",
    "ProjectedTyped.Execution.Packed.Stages.output_claim",
    "ProjectedTyped.Execution.ReadAt.end_claims",
    "ProjectedTyped.Execution.gate_arguments",
    "ProjectedTyped.Execution.Packed.TerminalUse.output",
    "ProjectedTyped.Execution.Form.Remaining.map_switch",
    "ProjectedTyped.Execution.TerminalReads.output",
    "ProjectedTyped.Execution.Experiment.TerminalUses.outputs",
    "ProjectedTyped.Execution.Experiment.pq128_of_terminal_uses",
    "ProjectedTyped.Execution.Experiment.pq128_service_extraction_values",
    "ProjectedTyped.Execution.termCell_injective",
    "ProjectedTyped.Execution.shapeCell_injective",
    "ProjectedTyped.Execution.verified_shape",
    "ProjectedTyped.Execution.zeroClaim_injective",
    "ProjectedTyped.Execution.zeroClaim_cell",
    "ProjectedTyped.Execution.pointVec_fixed",
    "ProjectedTyped.Execution.shapeCell_fixed",
    "ProjectedTyped.Execution.zeroClaim_fixed",
    "ProjectedTyped.Execution.factorRows_success",
    "ProjectedTyped.Execution.checked_subclaim",
    "ProjectedTyped.Execution.checked_factors",
    "ProjectedTyped.Execution.extraction_checks",
    "ProjectedTyped.Execution.zeroProofCell_injective",
    "ProjectedTyped.Execution.matrix_written",
    "ProjectedTyped.Execution.zero_written",
    "ProjectedTyped.Execution.zero_written_fixed",
    "ProjectedTyped.Execution.terminalCell_fixed",
    "ProjectedTyped.Execution.extraction_written",
    "ProjectedTyped.Execution.mapped_mask",
    "ProjectedTyped.Execution.terminal_columns",
    "ProjectedTyped.Execution.GateShapes.submitted_columns",
    "ProjectedTyped.Execution.terminal_indexed",
    "ProjectedTyped.Execution.direct_proof",
    "ProjectedTyped.Execution.first_cell",
    "ProjectedTyped.Execution.terminal_single",
    "ProjectedTyped.Execution.ZeroReplay.decodes",
    "ProjectedTyped.Execution.terminal_shape",
    "ProjectedTyped.Execution.terminal_run",
    "ProjectedTyped.Execution.CheckedSwitch.terminals",
    "ProjectedTyped.Execution.TerminalRows.fixed",
    "ProjectedTyped.Execution.TerminalRows.single",
    "ProjectedTyped.Execution.TerminalRows.indexed",
    "ProjectedTyped.Execution.terminal_points",
    "ProjectedTyped.Execution.TerminalReplay.decodes",
    "ProjectedTyped.Execution.TerminalReplay.at_gate",
    "ProjectedTyped.Execution.TerminalReplay.turns",
    "ProjectedTyped.Execution.terminal_handlers",
    "ProjectedTyped.Execution.terminal_source",
    "ProjectedTyped.Execution.ReaderLog.At.extracted",
    "ProjectedTyped.Execution.VerifiedTurns.output",
    "ProjectedTyped.Execution.Form.key_opening",
    "ProjectedTyped.Execution.RotationReads.operands",
    "ProjectedTyped.Execution.OrderedReads.of_openings",
    "ProjectedTyped.Execution.RotationReads.ordered",
    "ProjectedTyped.Execution.Experiment.RotationUses.traces",
    "ProjectedTyped.Execution.Experiment.pq128_of_rotation_uses",
    "ProjectedTyped.Execution.Experiment.pq128_service_terminals",
    "ProjectedTyped.Execution.degree_read",
    "ProjectedTyped.Execution.reduced_read",
    "ProjectedTyped.Execution.bound_zero_replay",
    "ProjectedTyped.Execution.ZeroRoundsReplay.wrapper",
    "ProjectedTyped.Execution.field_line",
    "ProjectedTyped.Execution.equality_read",
    "ProjectedTyped.Execution.split_read",
    "ProjectedTyped.Execution.wp_success",
    "ProjectedTyped.Execution.small_word",
    "ProjectedTyped.Execution.equality_count",
    "ProjectedTyped.Execution.first_count",
    "ProjectedTyped.Execution.field_grid_fixed",
    "ProjectedTyped.Execution.equality_replay",
    "ProjectedTyped.Execution.first_replay",
    "ProjectedTyped.Execution.first_vectors",
    "ProjectedTyped.Execution.first_claim_read",
    "ProjectedTyped.Execution.reduction_value",
    "ProjectedTyped.Execution.sample_pair",
    "ProjectedTyped.Execution.first_encode",
    "ProjectedTyped.Execution.reduce_replay",
    "ProjectedTyped.Execution.put_line",
    "ProjectedTyped.Execution.bound_claim_replay",
    "ProjectedTyped.Execution.reply_ok",
    "ProjectedTyped.Execution.field_reply",
    "ProjectedTyped.Execution.table_get",
    "ProjectedTyped.Execution.vec_index",
    "ProjectedTyped.Execution.lane_operands",
    "ProjectedTyped.Execution.lane_indices",
    "ProjectedTyped.Execution.lane_body",
    "ProjectedTyped.Execution.lane_loop",
    "ProjectedTyped.Execution.check_round_replay",
    "ProjectedTyped.Execution.updated_targets",
    "ProjectedTyped.Execution.packed_fixed",
    "ProjectedTyped.Execution.grid_row",
    "ProjectedTyped.Execution.fields_moved",
    "ProjectedTyped.Execution.round_body",
    "ProjectedTyped.Execution.round_loop",
    "ProjectedTyped.Execution.rounds_replay",
    "ProjectedTyped.Execution.round_cells",
    "ProjectedTyped.Execution.round_cells_fixed",
    "ProjectedTyped.Execution.dimensions_read",
    "ProjectedTyped.Execution.packed_replay",
    "ProjectedTyped.Execution.packed_accepted",
    "ProjectedTyped.Execution.played_count",
    "ProjectedTyped.Execution.packed_count",
    "ProjectedTyped.Execution.reduced_width_count",
    "ProjectedTyped.Execution.checked_initial",
    "ProjectedTyped.Execution.equality_value",
    "ProjectedTyped.Execution.final_query_size",
    "ProjectedTyped.Execution.outer_finished",
    "ProjectedTyped.Execution.outer_entry",
    "ProjectedTyped.Execution.first_cells_fixed",
    "ProjectedTyped.Execution.outer_prefix",
    "ProjectedTyped.Execution.outer_suffix",
    "ProjectedTyped.Execution.rust_size_bound",
    "ProjectedTyped.Execution.outer_accepted",
    "ProjectedTyped.Execution.verified_zero_rounds",
    "ProjectedTyped.Execution.verified_zero",
    "ProjectedTyped.Execution.zero_handlers",
    "ProjectedTyped.Execution.zero_readers",
    "ProjectedTyped.Execution.Experiment.SharedUses.terminals",
    "ProjectedTyped.Execution.Experiment.pq128_of_shared_uses",
    "ProjectedTyped.Execution.Experiment.pq128_service_zero",
    "ProjectedTyped.Execution.folded_injective",
    "ProjectedTyped.Execution.sharedCell_injective",
    "ProjectedTyped.Execution.translated_fold",
    "ProjectedTyped.Execution.TypedFold.width",
    "ProjectedTyped.Execution.TypedFold.checks",
    "ProjectedTyped.Execution.TypedFold.checked",
    "ProjectedTyped.Execution.zeroProof_fixed",
    "ProjectedTyped.Execution.accepted_zero_list",
    "ProjectedTyped.Execution.accepted_zeros",
    "ProjectedTyped.Execution.fold_body",
    "ProjectedTyped.Execution.fold_loop",
    "ProjectedTyped.Execution.pointGrid_fixed",
    "ProjectedTyped.Execution.shared_accepted",
    "ProjectedTyped.Execution.written_folded_vec",
    "ProjectedTyped.Execution.shared_written",
    "ProjectedTyped.Execution.shared_fixed",
    "ProjectedTyped.Execution.power_result",
    "ProjectedTyped.Execution.power_one",
    "ProjectedTyped.Execution.power_body",
    "ProjectedTyped.Execution.power_loop",
    "ProjectedTyped.Execution.replay_weights",
    "ProjectedTyped.Execution.weights_returned",
    "ProjectedTyped.Execution.product_factors",
    "ProjectedTyped.Execution.product_shape",
    "ProjectedTyped.Execution.product_cells",
    "ProjectedTyped.Execution.verified_product",
    "ProjectedTyped.Execution.Packed.Stages.dimensions",
    "ProjectedTyped.Execution.Packed.Stage.asked_at",
    "ProjectedTyped.Execution.Packed.Stage.column_at",
    "ProjectedTyped.Execution.Packed.Stages.column_copy",
    "ProjectedTyped.Execution.registered_product",
    "ProjectedTyped.Execution.ReplayedProduct.relation",
    "ProjectedTyped.Execution.covered_product",
    "ProjectedTyped.Execution.StageLog.product_slot",
    "ProjectedTyped.Execution.ReadAt.product_stage",
    "ProjectedTyped.Execution.ReturnedProduct.covered",
    "ProjectedTyped.Execution.submitted_product",
    "ProjectedTyped.Execution.product_handlers",
    "ProjectedTyped.Execution.submitted_rotation_profile",
    "ProjectedTyped.Execution.submitted_product_profile",
    "ProjectedTyped.Execution.product_source",
    "ProjectedTyped.Execution.LookupAt.shared_visit",
    "ProjectedTyped.Execution.ReadAt.accepted_fold",
    "ProjectedTyped.Execution.fused_product_packet",
    "ProjectedTyped.Execution.prefixed_product_packet",
    "ProjectedTyped.Execution.Form.AfterFolds.shapes",
    "ProjectedTyped.Execution.Form.AfterFolds.remaining",
    "ProjectedTyped.Execution.AfterFoldReads.replay",
    "ProjectedTyped.Execution.Experiment.AfterFoldUses.replay",
    "ProjectedTyped.Execution.Experiment.pq128_of_after_fold_uses",
    "ProjectedTyped.Execution.Experiment.pq128_service_products",
    "ProjectedTyped.Execution.direct_written",
    "ProjectedTyped.Execution.direct_fixed",
    "ProjectedTyped.Execution.accepted_direct_zero",
    "ProjectedTyped.Execution.directClaim_fixed",
    "ProjectedTyped.Execution.direct_reply",
    "ProjectedTyped.Execution.direct_accepted_log",
    "ProjectedTyped.Execution.direct_issued",
    "ProjectedTyped.Execution.DirectIssued.at_row",
    "ProjectedTyped.Execution.registered_direct",
    "ProjectedTyped.Execution.direct_relation",
    "ProjectedTyped.Execution.RotationBuild.unused_half",
    "ProjectedTyped.Execution.rotation_registry",
    "ProjectedTyped.Execution.direct_rotation_stages",
    "ProjectedTyped.Execution.direct_switch_stages",
    "ProjectedTyped.Execution.direct_stages",
    "ProjectedTyped.Execution.StageLog.direct_slot",
    "ProjectedTyped.Execution.ReadAt.direct_indexed",
    "ProjectedTyped.Execution.ReadAt.direct_stage",
    "ProjectedTyped.Execution.submitted_direct",
    "ProjectedTyped.Execution.direct_handlers",
    "ProjectedTyped.Execution.LookupAt.direct_visit",
    "ProjectedTyped.Execution.ReadAt.accepted_direct",
    "ProjectedTyped.Execution.direct_packet",
    "ProjectedTyped.Execution.Form.AfterProducts.shapes",
    "ProjectedTyped.Execution.Form.AfterProducts.afterFolds",
    "ProjectedTyped.Execution.AfterProductReads.replay",
    "ProjectedTyped.Execution.Experiment.AfterProductUses.replay",
    "ProjectedTyped.Execution.Experiment.pq128_of_after_product_uses",
    "ProjectedTyped.Execution.Experiment.pq128_service_all_products",
    "ProjectedTyped.Execution.sextic_inj",
    "ProjectedTyped.Execution.sextic_seq_inj",
    "ProjectedTyped.Execution.eval_cell_inj",
    "ProjectedTyped.Execution.eval_seq_inj",
    "ProjectedTyped.Execution.sextic_written",
    "ProjectedTyped.Execution.eval_written",
    "ProjectedTyped.Execution.sextic_fixed",
    "ProjectedTyped.Execution.sextic_vec_fixed",
    "ProjectedTyped.Execution.eval_cell_fixed",
    "ProjectedTyped.Execution.eval_seq_fixed",
    "ProjectedTyped.Execution.tree_point",
    "ProjectedTyped.Execution.tree_values",
    "ProjectedTyped.Execution.scalar_read",
    "ProjectedTyped.Execution.seed_replay",
    "ProjectedTyped.Execution.seed_accepted",
    "ProjectedTyped.Execution.cubic_inj",
    "ProjectedTyped.Execution.cubic_written",
    "ProjectedTyped.Execution.cubic_fixed",
    "ProjectedTyped.Execution.cast_index",
    "ProjectedTyped.Execution.scalar_read_more",
    "ProjectedTyped.Execution.cubic_sum",
    "ProjectedTyped.Execution.sextic_compare",
    "ProjectedTyped.Execution.cubic_eval",
    "ProjectedTyped.Execution.cubic_body",
    "ProjectedTyped.Execution.cubic_loop",
    "ProjectedTyped.Execution.cubic_accepted",
    "ProjectedTyped.Execution.layer_fixed",
    "ProjectedTyped.Execution.layer_written",
    "ProjectedTyped.Execution.checked_cubics",
    "ProjectedTyped.Execution.unmarshal_point",
    "ProjectedTyped.Execution.unmarshal_evals",
    "ProjectedTyped.Execution.layer_mix",
    "ProjectedTyped.Execution.layer_check",
    "ProjectedTyped.Execution.layer_lengths",
    "ProjectedTyped.Execution.layer_replay",
    "ProjectedTyped.Execution.layer_accepted",
    "ProjectedTyped.Execution.history_fixed",
    "ProjectedTyped.Execution.layers_answer_fixed",
    "ProjectedTyped.Execution.layers_body",
    "ProjectedTyped.Execution.layers_loop",
    "ProjectedTyped.Execution.layer_table_fixed",
    "ProjectedTyped.Execution.layer_table_written",
    "ProjectedTyped.Execution.seed_pair_fixed",
    "ProjectedTyped.Execution.layers_accepted",
    "ProjectedTyped.Execution.tuple_word_inj",
    "ProjectedTyped.Execution.tuple_row_inj",
    "ProjectedTyped.Execution.tuple_table_inj",
    "ProjectedTyped.Execution.tuple_row_fixed",
    "ProjectedTyped.Execution.tuple_table_fixed",
    "ProjectedTyped.Execution.draw_powers",
    "ProjectedTyped.Execution.draw_values",
    "ProjectedTyped.Execution.draw_test",
    "ProjectedTyped.Execution.reciprocal_replay",
    "ProjectedTyped.Execution.draw_replay",
    "ProjectedTyped.Execution.draw_accepted",
    "ProjectedTyped.Execution.repeat_config_inj",
    "ProjectedTyped.Execution.count_table_inj",
    "ProjectedTyped.Execution.repeat_config_fixed",
    "ProjectedTyped.Execution.request_fixed",
    "ProjectedTyped.Execution.count_table_fixed",
    "ProjectedTyped.Execution.count_vector_written",
    "ProjectedTyped.Execution.ticket_fixed",
    "ProjectedTyped.Execution.tickets_fixed",
    "ProjectedTyped.Execution.repeat_columns",
    "ProjectedTyped.Execution.pair_indices",
    "ProjectedTyped.Execution.top_rows",
    "ProjectedTyped.Execution.pair_cell_inj",
    "ProjectedTyped.Execution.repeat_product",
    "ProjectedTyped.Execution.pair_product",
    "ProjectedTyped.Execution.repeat_indices",
    "ProjectedTyped.Execution.repeat_body",
    "ProjectedTyped.Execution.repeat_loop",
    "ProjectedTyped.Execution.repeat_accepted",
    "ProjectedTyped.Execution.requests_fixed",
    "ProjectedTyped.Execution.counts_fixed",
    "ProjectedTyped.Execution.counts_written",
    "ProjectedTyped.Execution.count_read",
    "ProjectedTyped.Execution.ticket_index",
    "ProjectedTyped.Execution.top_body",
    "ProjectedTyped.Execution.top_loop",
    "ProjectedTyped.Execution.top_accepted",
    "ProjectedTyped.Execution.lookup_written",
    "ProjectedTyped.Execution.lookup_fixed",
    "ProjectedTyped.Execution.algebra_fixed",
    "ProjectedTyped.Execution.algebra_read",
    "ProjectedTyped.Execution.algebra_handlers",
    "ProjectedTyped.Execution.Gkr.located_lookup",
    "ProjectedTyped.Execution.LookupAt.invocation",
    "ProjectedTyped.Execution.LookupAt.algebra_invocation",
    "ProjectedTyped.Execution.request_cell_inj",
    "ProjectedTyped.Execution.request_table_inj",
    "ProjectedTyped.Execution.count_vector_inj",
    "ProjectedTyped.Execution.multiplicity_table_inj",
    "ProjectedTyped.Execution.size_word_inj",
    "ProjectedTyped.Execution.total_check",
    "ProjectedTyped.Execution.AlgebraRead.methods",
    "ProjectedTyped.Execution.lookup_checked",
    "ProjectedTyped.Execution.copy_requests",
    "ProjectedTyped.Execution.canonical_inputs",
    "ProjectedTyped.Execution.lookup_setup",
    "ProjectedTyped.Execution.measured_handlers",
    "ProjectedTyped.Execution.jobs_at",
    "ProjectedTyped.Execution.linear_fixed",
    "ProjectedTyped.Execution.terms_fixed",
    "ProjectedTyped.Execution.stable_jobs",
    "ProjectedTyped.Execution.jobs_installed",
    "ProjectedTyped.Execution.job_handlers",
    "ProjectedTyped.Execution.LookupAt.job_invocation",
    "ProjectedTyped.Execution.request_units",
    "ProjectedTyped.Execution.flight_setup",
    "ProjectedTyped.Execution.flight_handlers",
    "ProjectedTyped.Execution.submitted_helper_profile",
    "ProjectedTyped.Execution.submitted_last_profile",
    "ProjectedTyped.Execution.submitted_lookup_profile",
    "ProjectedTyped.Execution.padded_handlers",
    "ProjectedTyped.Execution.padded_geometry",
    "ProjectedTyped.Execution.borrowed_commitments_inj",
    "ProjectedTyped.Execution.borrowed_oracles_inj",
    "ProjectedTyped.Execution.root_address_length",
    "ProjectedTyped.Execution.oracle_slice_length",
    "ProjectedTyped.Execution.digit_lengths",
    "ProjectedTyped.Execution.ordered_length",
    "ProjectedTyped.Execution.source_builders",
    "ProjectedTyped.Execution.direct_root_count",
    "ProjectedTyped.Execution.registry_handlers",
    "ProjectedTyped.Execution.registry_geometry",
    "ProjectedTyped.Execution.LookupAt.verified_invocation",
    "ProjectedTyped.Execution.source_table_inj",
    "ProjectedTyped.Execution.linear_terms_inj",
    "ProjectedTyped.Execution.linear_cell_inj",
    "ProjectedTyped.Execution.form_table_inj",
    "ProjectedTyped.Execution.ticket_datum_inj",
    "ProjectedTyped.Execution.ticket_table_inj",
    "ProjectedTyped.Execution.Gkr.Methods.point_size",
    "ProjectedTyped.Execution.leaf_scalar_read",
    "ProjectedTyped.Execution.leaf_project_read",
    "ProjectedTyped.Execution.leaf_terminal_read",
    "ProjectedTyped.Execution.leaf_no_matrix",
    "ProjectedTyped.Execution.leaf_compared",
    "ProjectedTyped.Execution.VerifiedInvocation.compared",
    "ProjectedTyped.Execution.leaf_handlers",
    "ProjectedTyped.Execution.direct_leaf_guard",
    "ProjectedTyped.Execution.LookupAt.compared_invocation",
    "ProjectedTyped.Execution.rep_table_inj",
    "ProjectedTyped.Execution.leaf_matrix_inj",
    "ProjectedTyped.Execution.leaf_pair_inj",
    "ProjectedTyped.Execution.leaf_matrices_inj",
    "ProjectedTyped.Execution.typed_selection",
    "ProjectedTyped.Execution.ComparedInvocation.returned",
    "ProjectedTyped.Execution.selection_handlers",
    "ProjectedTyped.Execution.direct_selection_guard",
    "ProjectedTyped.Execution.LookupAt.returned_invocation",
    "ProjectedTyped.Execution.encoded_query",
    "ProjectedTyped.Execution.dense_question",
    "ProjectedTyped.Execution.claim_packet",
    "ProjectedTyped.Execution.put_retained_inj",
    "ProjectedTyped.Execution.claim_packet_fixed",
    "ProjectedTyped.Execution.Packed.Stage.delivered",
    "ProjectedTyped.Execution.lookup_registered",
    "ProjectedTyped.Execution.lookup_delivered",
    "ProjectedTyped.Execution.picked_reply_fixed",
    "ProjectedTyped.Execution.LookupAt.wrapped_invocation",
    "ProjectedTyped.Execution.ReadAt.direct_delivery",
    "ProjectedTyped.Execution.ReadAt.direct_steps",
    "ProjectedTyped.Execution.projection_grid_inj",
    "ProjectedTyped.Execution.split_point_read",
    "ProjectedTyped.Execution.check_projection_read",
    "ProjectedTyped.Execution.Gkr.Partition.scalar_length",
    "ProjectedTyped.Execution.stacked_projection",
    "ProjectedTyped.Execution.projection_written",
    "ProjectedTyped.Execution.projection_grid_at",
    "ProjectedTyped.Execution.Gkr.projection_fields",
    "ProjectedTyped.Execution.Gkr.stacked_rows",
    "ProjectedTyped.Execution.projection_handlers",
    "ProjectedTyped.Execution.stacked_claim_fixed",
    "ProjectedTyped.Execution.LookupAt.stack_test",
    "ProjectedTyped.Execution.ReadAt.opening_profiles",
    "ProjectedTyped.Execution.stacked_stage_length",
    "ProjectedTyped.Execution.stacked_registered",
    "ProjectedTyped.Execution.Gkr.Projection.gate_count",
    "ProjectedTyped.Execution.stacked_delivered",
    "ProjectedTyped.Execution.stacked_copied",
    "ProjectedTyped.Execution.ReadAt.stacked_invoked",
    "ProjectedTyped.Execution.Gkr.Paired.calls",
    "ProjectedTyped.Execution.submitted_gate_bits",
    "ProjectedTyped.Execution.Form.stacked",
    "ProjectedTyped.Execution.ReadAt.stacked_lookups",
    "ProjectedTyped.Execution.ReadAt.registry_order",
    "ProjectedTyped.Execution.ReadAt.direct_indices",
    "ProjectedTyped.Execution.lookup_ordered",
    "ProjectedTyped.Execution.ReadAt.direct_ordered",
    "ProjectedTyped.Execution.source_table_injective",
    "ProjectedTyped.Execution.representative_position",
    "ProjectedTyped.Execution.Gkr.Delivered.direct_column",
    "ProjectedTyped.Execution.Gkr.Delivered.direct_copied",
    "ProjectedTyped.Execution.catalog_complete",
    "ProjectedTyped.Execution.Gkr.Catalog.referenced",
    "ProjectedTyped.Execution.Gkr.Catalog.used_mask",
    "ProjectedTyped.Execution.alias_stamp_inj",
    "ProjectedTyped.Execution.alias_key_match",
    "ProjectedTyped.Execution.alias_positions",
    "ProjectedTyped.Execution.translated_alias_sound",
    "ProjectedTyped.Execution.translated_rows_same",
    "ProjectedTyped.Execution.marked_slots",
    "ProjectedTyped.Execution.alias_grid_at",
    "ProjectedTyped.Execution.Gkr.KeyOrder.aliased",
    "ProjectedTyped.Execution.PublicGrid.rectangle",
    "ProjectedTyped.Execution.batch_initial_size",
    "ProjectedTyped.Execution.batch_dimensions",
    "ProjectedTyped.Execution.initial_width",
    "ProjectedTyped.Execution.rectangle_width",
    "ProjectedTyped.Execution.batch_width",
    "ProjectedTyped.Execution.expected_width",
    "ProjectedTyped.Execution.role_sizes",
    "ProjectedTyped.Execution.batch_measured",
    "ProjectedTyped.Execution.direct_measured",
    "ProjectedTyped.Execution.borrowed_size",
    "ProjectedTyped.Execution.schedule_size",
    "ProjectedTyped.Execution.scheduled_count",
    "ProjectedTyped.Execution.listed_count",
    "ProjectedTyped.Execution.key_measured",
    "ProjectedTyped.Execution.Domain.batched",
    "ProjectedTyped.Execution.ReadAt.switch_count",
    "ProjectedTyped.Execution.key_gate_counts",
    "ProjectedTyped.Execution.listed_dimensions",
    "ProjectedTyped.Execution.ReadAt.switch_dimensions",
    "ProjectedTyped.Execution.submitted_rotation_numbers",
    "ProjectedTyped.Execution.rotation_gate_counts",
    "ProjectedTyped.Execution.rotation_measured",
    "ProjectedTyped.Execution.ReadAt.rotation_count",
    "ProjectedTyped.Execution.ReadAt.rotation_dimensions",
    "ProjectedTyped.Execution.ReadAt.batch_sized",
    "ProjectedTyped.Execution.direct_rows",
    "ProjectedTyped.Execution.direct_bound",
    "ProjectedTyped.Execution.ReadAt.direct_sized",
    "ProjectedTyped.Execution.ReadAt.sized",
    "ProjectedInputs.lengths", "ProjectedSchedule.actual", "ProjectedSchedule.count", "ProjectedSchedule.same",
    "ProjectedSchedule.label_of", "ProjectedSchedule.stage_of", "ProjectedSchedule.stage_labels",
    "ProjectedSchedule.layout_of", "ProjectedSchedule.census", "ProjectedSchedule.returns",
    "ProjectedSchedule.schedule", "ProjectedColumns.KeyColumns.length",
    "ProjectedColumns.borrow_result", "ProjectedColumns.Calls.methods", "ProjectedColumns.Calls.settings",
    "RustMachine.Native.StackRun.PathCheck.check",
    "RustMachine.Native.StackRun.PathCheck.replay", "RustMachine.Native.StackRun.PathCheck.ask",
    "RustMachine.Native.StackRun.PathCheck.result_true",
    "RustMachine.Native.StackRun.PathCheck.word_sites",
    "RustMachine.Native.StackRun.PathCheck.local_formula",
    "RustMachine.Native.StackRun.PathCheck.procedure",
    "RustMachine.Native.StackRun.PathCheck.lower_word",
    "RustMachine.Native.StackRun.PathCheck.feed",
    "RustMachine.Native.StackRun.PathCheck.demand_iff",
    "RustMachine.Native.StackRun.PathCheck.input_iff",
    "RustMachine.Native.StackRun.PathCheck.argument_eq",
    "RustMachine.Native.StackRun.PathCheck.input_eq",
    "RustMachine.Native.StackRun.PathCheck.computed",
    "RustMachine.Native.StackRun.PathCheck.uses_word",
    "RustMachine.Native.StackRun.PathCheck.supply",
    "RustMachine.Native.StackRun.PathCheck.adjusted_regs",
    "RustMachine.Native.StackRun.PathCheck.nonempty",
    "RustMachine.Native.StackRun.PathCheck.is_empty",
    "RustMachine.Native.StackRun.PathCheck.write_any",
    "RustMachine.Native.StackRun.PathCheck.write_read",
    "RustMachine.Native.StackRun.PathCheck.written",
    "RustMachine.Native.StackRun.PathCheck.query_slot",
    "RustMachine.Native.StackRun.PathCheck.queries_put",
    "RustMachine.Native.StackRun.PathCheck.same_receiver",
    "RustMachine.Native.StackRun.PathCheck.edges",
    "RustMachine.Native.StackRun.PathCheck.start_live",
    "RustMachine.Native.StackRun.PathCheck.begin_run",
    "RustMachine.Native.StackRun.PathCheck.done",
    "RustMachine.Native.StackRun.PathCheck.position",
    "RustMachine.Native.StackRun.PathCheck.advance_put",
    "RustMachine.Native.StackRun.PathCheck.parallel",
    "RustMachine.Native.StackRun.PathCheck.visit_return",
    "RustMachine.Native.StackRun.PathCheck.record_return",
    "RustMachine.Native.StackRun.PathCheck.external",
    "RustMachine.Native.StackRun.PathCheck.release",
    "RustMachine.Native.StackRun.PathCheck.parent_args",
    "RustMachine.Native.StackRun.PathCheck.decoded",
    "RustMachine.Native.StackRun.PathCheck.record_parent",
    "RustMachine.Native.StackRun.PathCheck.packet",
    "RustMachine.Native.StackRun.PathCheck.calls",
    "RustMachine.Native.StackRun.PathCheck.moved",
    "RustMachine.Native.StackRun.PathCheck.node_answer",
    "RustMachine.Native.StackRun.PathCheck.answers",
    "RustMachine.Native.StackRun.PathCheck.verify",
    "RustMachine.Native.StackRun.PathCheck.verified",
    "RustMachine.Native.StackRun.PathCheck.accepted",
    "RustMachine.Native.StackRun.PathCheck.checked",
    "RustMachine.Native.StackRun.PathCheck.all_layers",
    "RustMachine.Native.StackRun.PathCheck.read_root",
    "RustMachine.Native.StackRun.PathCheck.layer_result",
    "RustMachine.Native.StackRun.PathCheck.extend_layers",
    "RustMachine.Native.StackRun.PathCheck.extend_rows",
    "RustMachine.Native.StackRun.PathCheck.run_rows",
    "RustMachine.Native.StackRun.PathCheck.lone_step",
    "RustMachine.Native.StackRun.PathCheck.join_step",
    "RustMachine.Native.StackRun.PathCheck.put_result",
    "RustMachine.Native.StackRun.PathCheck.drop_head",
    "RustMachine.Native.StackRun.PathCheck.first_row",
    "RustMachine.Native.StackRun.PathCheck.first_aux",
    "RustMachine.Native.StackRun.PathCheck.row_lt",
    "RustMachine.Native.StackRun.PathCheck.zero_mod",
    "RustMachine.Native.StackRun.PathCheck.key_step",
    "RustMachine.Native.StackRun.PathCheck.first_small",
    "RustMachine.Native.StackRun.PathCheck.answers_of",
    "RustMachine.Native.StackRun.PathCheck.Prefix.answers",
    "RustMachine.Native.StackRun.PathCheck.fresh",
    "RustMachine.Native.StackRun.PathCheck.demand",
    "RustMachine.Native.StackRun.PathCheck.Prefix.update",
    "RustMachine.Native.StackRun.PathCheck.collect",
    "RustMachine.Native.StackRun.PathCheck.next_key",
    "RustMachine.Native.StackRun.PathCheck.finish",
    "RustMachine.Native.StackRun.PathCheck.byte_val",
    "RustMachine.Native.StackRun.PathCheck.word_val",
    "RustMachine.Native.StackRun.PathCheck.level_eq",
    "RustMachine.Native.StackRun.PathCheck.parent_eq",
    "RustMachine.Native.StackRun.PathCheck.distinct",
    "RustMachine.Native.StackRun.PathCheck.split_answers",
    "RustMachine.Native.StackRun.PathCheck.singleton",
    "RustMachine.Native.StackRun.PathCheck.zip_rows",
    "RustMachine.Native.StackRun.PathCheck.empty_rows",
    "RustMachine.Native.StackRun.PathCheck.initial_rows",
    "RustMachine.Native.StackRun.PathCheck.keys_ordered",
    "RustMachine.Native.StackRun.PathCheck.check_step",
    "RustMachine.Native.StackRun.PathCheck.validate",
    "RustMachine.Native.StackRun.PathCheck.at_least",
    "RustMachine.Native.StackRun.PathCheck.max_len", "RustMachine.Native.StackRun.PathCheck.add",
    "RustMachine.Native.StackRun.PathCheck.inc", "RustMachine.Native.StackRun.PathCheck.bump",
    "RustMachine.Native.StackRun.PathCheck.dec",
    "RustMachine.Native.StackRun.PathCheck.reduce_half",
    "RustMachine.Native.StackRun.PathCheck.parity",
    "RustMachine.Native.StackRun.PathCheck.shifted",
    "RustMachine.Native.StackRun.PathCheck.slice_index",
    "RustMachine.Native.StackRun.PathCheck.vec_index",
    "RustMachine.Native.StackRun.PathCheck.push",
    "RustMachine.Native.StackRun.PathCheck.program",
    "RustMachine.Native.StackRun.PathCheck.decode",
    "RustMachine.Native.StackRun.PathCheck.recover",
    "RustMachine.Native.StackRun.node_rules",
    "RustMachine.Native.StackRun.path_rules",
    "RustMachine.Native.StackRun.TableRun.no_exports",
    "RustMachine.Native.StackRun.TableRun.supported",
    "RustMachine.Native.StackRun.TableRun.batch_input",
    "RustMachine.Native.StackRun.TableRun.tables",
    "RustMachine.Native.StackRun.TableRun.paths",
    "RustMachine.Native.StackRun.TableRun.record",
    "RustMachine.Native.StackRun.TableRun.rules",
    "RustMachine.Native.StackRun.TableRun.project",
    "RustMachine.Native.StackRun.TableRun.table",
    "RustMachine.Native.StackRun.TableRun.path",
    "RustMachine.Native.StackRun.TableRun.group_path",
    "RustMachine.Native.StackRun.TableRun.group_vote",
    "RustMachine.Native.StackRun.TableRun.identify",
    "RustMachine.Native.StackRun.TableRun.all_groups",
    "RustMachine.Native.StackRun.TableRun.group_checked",
    "RustMachine.Native.StackRun.TableRun.reply_digest",
    "RustMachine.Native.StackRun.TableRun.encoded",
    "RustMachine.Native.StackRun.TableRun.column_bytes",
    "RustMachine.Native.StackRun.TableRun.base_bytes",
    "RustMachine.Native.StackRun.TableRun.lift_result",
    "RustMachine.Native.StackRun.TableRun.base_result",
    "RustMachine.Native.StackRun.TableRun.column_message",
    "RustMachine.Native.StackRun.TableRun.base_message",
    "RustMachine.Native.StackRun.TableRun.block_slot",
    "RustMachine.Native.StackRun.TableRun.block_result",
    "RustMachine.Native.StackRun.TableRun.child_frames",
    "RustMachine.Native.StackRun.TableRun.row_hash",
    "RustMachine.Native.StackRun.TableRun.rows_checked",
    "RustMachine.Native.StackRun.TableRun.leaf_view",
    "RustMachine.Native.StackRun.TableRun.returned_leaves",
    "RustMachine.Native.StackRun.TableRun.group_leaf_run",
    "RustMachine.Native.StackRun.TableRun.group_rows",
    "RustMachine.Native.StackRun.TableRun.selected_checked",
    "RustMachine.Native.StackRun.TableRun.every_group",
    "RustMachine.Native.StackRun.TableRun.verified_table",
    "RustMachine.Native.StackRun.TableRun.compatible",
    "RustMachine.Native.StackRun.TableRun.read_block",
    "RustMachine.Native.StackRun.TableRun.leaf_at",
    "RustMachine.Native.StackRun.TableRun.replay_row",
    "RustMachine.Native.StackRun.TableRun.leaf_execution",
    "RustMachine.Native.StackRun.TableRun.group_execution",
    "RustMachine.Native.StackRun.TableRun.every_execution",
    "RustMachine.Native.StackRun.TableRun.table_execution",
    "RustMachine.Native.StackRun.TableRun.standard_words",
    "RustMachine.Native.StackRun.TableRun.parameter_input",
    "RustMachine.Native.StackRun.TableRun.recorded_digest",
    "RustMachine.Native.StackRun.TableRun.parameter_execution",
    "RustMachine.Native.StackRun.TableRun.encoded_packet",
    "RustMachine.Native.StackRun.TableRun.plain_context_result",
    "RustMachine.Native.StackRun.TableRun.lift_context_result",
    "RustMachine.Native.StackRun.TableRun.serialized_execution",
    "RustMachine.Native.StackRun.TableRun.matrix_context_result",
    "RustMachine.Native.StackRun.TableRun.matrix_context_execution",
    "RustMachine.Native.StackRun.TableRun.context_execution",
    "RustMachine.Native.StackRun.TableRun.single_slot",
    "RustMachine.Native.StackRun.TableRun.group_slot",
    "RustMachine.Native.StackRun.TableRun.single_closure",
    "RustMachine.Native.StackRun.TableRun.group_closure",
    "RustMachine.Native.StackRun.TableRun.root_compatible",
    "RustMachine.Native.StackRun.TableRun.branch_iff",
    "RustMachine.Native.StackRun.TableRun.bound_computed",
    "RustMachine.Native.StackRun.TableRun.bound_linked",
    "RustMachine.Native.StackRun.TableRun.plain_root_slot",
    "RustMachine.Native.StackRun.TableRun.lift_root_slot",
    "RustMachine.Native.StackRun.TableRun.lift_wrapper_slot",
    "RustMachine.Native.StackRun.TableRun.root_slot",
    "RustMachine.Native.StackRun.TableRun.recorded_root",
    "RustMachine.Native.StackRun.TableRun.root_execution",
    "RustMachine.Native.StackRun.TableRun.asU32_val",
    "RustMachine.Native.StackRun.TableRun.typed_words",
    "RustMachine.Native.StackRun.TableRun.from_slices",
    "RustMachine.Native.StackRun.TableRun.real_binders",
    "RustMachine.Native.StackRun.TableRun.scan_roots",
    "RustMachine.Native.StackRun.TableRun.root_checks",
    "RustMachine.Native.StackRun.TableRun.item_linked",
    "RustMachine.Native.StackRun.TableRun.root_read",
    "RustMachine.Native.StackRun.TableRun.loop_step",
    "RustMachine.Native.StackRun.TableRun.loop_done",
    "RustMachine.Native.StackRun.TableRun.roots_loop",
    "RustMachine.Native.StackRun.TableRun.roots_replay",
    "RustMachine.Native.StackRun.TableRun.roots_execution",
    "RustMachine.Native.StackRun.TableRun.root_location",
    "RustMachine.Native.StackRun.TableRun.unique_root_slot",
    "RustMachine.Native.StackRun.TableRun.replies_length",
    "RustMachine.Native.StackRun.TableRun.replies_hit",
    "RustMachine.Native.StackRun.TableRun.lookup_root",
    "RustMachine.Native.StackRun.TableRun.reader_checks",
    "RustMachine.Native.StackRun.TableRun.roots_observed",
    "RustMachine.Native.StackRun.TableRun.row_reply",
    "RustMachine.Native.StackRun.RootsRun.slots_checked",
    "RustMachine.Native.StackRun.RootsRun.positions",
    "RustMachine.Native.StackRun.RootsRun.positions_iff",
    "RustMachine.Native.StackRun.RootsRun.dead",
    "RustMachine.Native.StackRun.RootsRun.written",
    "RustMachine.Native.StackRun.RootsRun.located_ops",
    "RustMachine.Native.StackRun.RootsRun.increment",
    "RustMachine.Native.StackRun.RootsRun.procedure",
    "RustMachine.Native.StackRun.RootsRun.lower_word",
    "RustMachine.Native.StackRun.RootsRun.feed",
    "RustMachine.Native.StackRun.RootsRun.read_word",
    "RustMachine.Native.StackRun.RootsRun.advance_counter",
    "RustMachine.Native.StackRun.RootsRun.length_test",
    "RustMachine.Native.StackRun.RootsRun.loop_test",
    "RustMachine.Native.StackRun.RootsRun.matched",
    "RustMachine.Native.StackRun.RootsRun.size_10",
    "RustMachine.Native.StackRun.RootsRun.test_10",
    "RustMachine.Native.StackRun.RootsRun.size_13",
    "RustMachine.Native.StackRun.RootsRun.test_13",
    "RustMachine.Native.StackRun.RootsRun.size_14",
    "RustMachine.Native.StackRun.RootsRun.test_14",
    "RustMachine.Native.StackRun.RootsRun.size_15",
    "RustMachine.Native.StackRun.RootsRun.test_15",
    "RustMachine.Native.StackRun.RootsRun.size_16",
    "RustMachine.Native.StackRun.RootsRun.test_16",
    "RustMachine.Native.StackRun.RootsRun.size_21",
    "RustMachine.Native.StackRun.RootsRun.test_21",
    "RustMachine.Native.StackRun.RootsRun.setup_ready",
    "RustMachine.Native.StackRun.RootsRun.reply_succ",
    "RustMachine.Native.StackRun.RootsRun.step_ready",
    "RustMachine.Native.StackRun.RootsRun.cursor_tag",
    "RustMachine.Native.StackRun.RootsRun.mode_tag",
    "RustMachine.Native.StackRun.RootsRun.accepted_tag",
    "RustMachine.Native.StackRun.RootsRun.less_one",
    "RustMachine.Native.StackRun.RootsRun.ready_10",
    "RustMachine.Native.StackRun.RootsRun.ready_13",
    "RustMachine.Native.StackRun.RootsRun.ready_14",
    "RustMachine.Native.StackRun.RootsRun.ready_15",
    "RustMachine.Native.StackRun.RootsRun.ready_16",
    "RustMachine.Native.StackRun.RootsRun.ready_21",
    "RustMachine.Native.StackRun.RootsRun.finish",
    "RustMachine.Native.StackRun.RootsRun.required",
    "RustMachine.Native.StackRun.RootsRun.agrees",
    "RustMachine.Native.StackRun.RootsRun.start",
    "RustMachine.Native.StackRun.RootsRun.progress",
    "RustMachine.Native.StackRun.RootsRun.same_receiver",
    "RustMachine.Native.StackRun.RootsRun.written_step",
    "RustMachine.Native.StackRun.RootsRun.edges",
    "RustMachine.Native.StackRun.RootsRun.visit_return",
    "RustMachine.Native.StackRun.RootsRun.parallel",
    "RustMachine.Native.StackRun.RootsRun.external",
    "RustMachine.Native.StackRun.RootsRun.packet",
    "RustMachine.Native.StackRun.RootsRun.all_replies",
    "RustMachine.Native.StackRun.RootsRun.read_back",
    "RustMachine.Native.StackRun.RootsRun.done",
    "RustMachine.Native.StackRun.RootsRun.lift_context",
    "RustMachine.Native.StackRun.RootsRun.plain_context",
    "RustMachine.Native.StackRun.RootsRun.root_args",
    "RustMachine.Native.StackRun.RootsRun.live_row",
    "RustMachine.Native.StackRun.RootsRun.sent",
    "RustMachine.Native.StackRun.RootsRun.inner",
    "RustMachine.Native.StackRun.RootsRun.position",
    "RustMachine.Native.StackRun.RootsRun.value",
    "RustMachine.Native.StackRun.RootsRun.calls",
    "RustMachine.Native.StackRun.TableRun.release_size",
    "RustMachine.Native.StackRun.TableRun.bulk_refs",
    "RustMachine.Native.StackRun.TableRun.bulk_child",
    "RustMachine.Native.StackRun.TableRun.bulk_bytes",
    "RustMachine.Native.StackRun.TableRun.bulk_output",
    "RustMachine.Native.StackRun.TableRun.bulk_slot",
    "RustMachine.Native.StackRun.TableRun.bulk_reply",
    "RustMachine.Native.StackRun.BulkRun.slots_checked",
    "RustMachine.Native.StackRun.BulkRun.positions",
    "RustMachine.Native.StackRun.BulkRun.positions_iff",
    "RustMachine.Native.StackRun.BulkRun.dead",
    "RustMachine.Native.StackRun.BulkRun.written",
    "RustMachine.Native.StackRun.BulkRun.prepare_all",
    "RustMachine.Native.StackRun.BulkRun.write_all",
    "RustMachine.Native.StackRun.BulkRun.allocates",
    "RustMachine.Native.StackRun.BulkRun.header_fits",
    "RustMachine.Native.StackRun.BulkRun.nested_inj",
    "RustMachine.Native.StackRun.BulkRun.size_inj",
    "RustMachine.Native.StackRun.BulkRun.bytes_slice",
    "RustMachine.Native.StackRun.BulkRun.recovered",
    "RustMachine.Native.StackRun.BulkRun.packet_bytes",
    "RustMachine.Native.StackRun.BulkRun.raw_call",
    "RustMachine.Native.StackRun.BulkRun.operands",
    "RustMachine.Native.StackRun.BulkRun.sink",
    "RustMachine.Native.StackRun.BulkRun.send",
    "RustMachine.Native.StackRun.BulkRun.create",
    "RustMachine.Native.StackRun.BulkRun.absorb",
    "RustMachine.Native.StackRun.BulkRun.reset",
    "RustMachine.Native.StackRun.BulkRun.returned",
    "RustMachine.Native.StackRun.BulkRun.located_ops",
    "RustMachine.Native.StackRun.BulkRun.increment",
    "RustMachine.Native.StackRun.BulkRun.successor",
    "RustMachine.Native.StackRun.BulkRun.lower_word",
    "RustMachine.Native.StackRun.BulkRun.read_word",
    "RustMachine.Native.StackRun.BulkRun.header_tag",
    "RustMachine.Native.StackRun.BulkRun.next_tag",
    "RustMachine.Native.StackRun.BulkRun.metadata",
    "RustMachine.Native.StackRun.BulkRun.safe_index",
    "RustMachine.Native.StackRun.BulkRun.count_tag",
    "RustMachine.Native.StackRun.BulkRun.width_tag",
    "RustMachine.Native.StackRun.BulkRun.option_tag",
    "RustMachine.Native.StackRun.BulkRun.encoded_tag",
    "RustMachine.Native.StackRun.BulkRun.required",
    "RustMachine.Native.StackRun.BulkRun.checked",
    "RustMachine.Native.StackRun.BulkRun.stable",
    "RustMachine.Native.StackRun.BulkRun.start_stage",
    "RustMachine.Native.StackRun.BulkRun.end_stage",
    "RustMachine.Native.StackRun.BulkRun.keep",
    "RustMachine.Native.StackRun.BulkRun.start",
    "RustMachine.Native.StackRun.BulkRun.done",
    "RustMachine.Native.StackRun.BulkRun.same_receiver",
    "RustMachine.Native.StackRun.BulkRun.written_step",
    "RustMachine.Native.StackRun.BulkRun.previous",
    "RustMachine.Native.StackRun.BulkRun.progress",
    "RustMachine.Native.StackRun.BulkRun.edges",
    "RustMachine.Native.StackRun.BulkRun.unwrap_tag",
    "RustMachine.Native.StackRun.BulkRun.unwrap",
    "RustMachine.Native.StackRun.BulkRun.put",
    "RustMachine.Native.StackRun.BulkRun.selected",
    "RustMachine.Native.StackRun.BulkRun.child_args",
    "RustMachine.Native.StackRun.BulkRun.row_source",
    "RustMachine.Native.StackRun.BulkRun.child_operands",
    "RustMachine.Native.StackRun.BulkRun.lower_free",
    "RustMachine.Native.StackRun.BulkRun.packet",
    "RustMachine.Native.StackRun.BulkRun.singleton_digest",
    "RustMachine.Native.StackRun.BulkRun.calls",
    "RustMachine.Native.StackRun.BulkRun.parallel",
    "RustMachine.Native.StackRun.BulkRun.packet_ok",
    "RustMachine.Native.StackRun.BulkRun.observe",
    "RustMachine.Native.StackRun.BulkRun.matched",
    "RustMachine.Native.StackRun.BulkRun.update_view",
    "RustMachine.Native.StackRun.BulkRun.reset_view",
    "RustMachine.Native.StackRun.BulkRun.fits",
    "RustMachine.Native.StackRun.BulkRun.at_return",
    "RustMachine.Native.StackRun.BulkRun.visit",
    "RustMachine.Native.StackRun.BulkRun.external",
    "RustMachine.Native.StackRun.TableRun.extension_bytes",
    "RustMachine.Native.StackRun.TableRun.extension_slot",
    "RustMachine.Native.StackRun.TableRun.keyed",
    "RustMachine.Native.StackRun.TableRun.open_refs",
    "RustMachine.Native.StackRun.TableRun.opening_child",
    "RustMachine.Native.StackRun.TableRun.Opening.StoredAt.stored",
    "RustMachine.Native.StackRun.TableRun.id_count",
    "RustMachine.Native.StackRun.TableRun.opening_tree",
    "RustMachine.Native.StackRun.TableRun.opening_vote",
    "RustMachine.Native.StackRun.TableRun.open_certificate",
    "RustMachine.Native.StackRun.TableRun.real_compatible",
    "RustMachine.Native.StackRun.TableRun.OpenCertificate.distinct",
    "RustMachine.Native.StackRun.TableRun.output_size",
    "RustMachine.Native.StackRun.TableRun.output_at",
    "RustMachine.Native.StackRun.TableRun.OpenCertificate.read",
    "RustMachine.Native.StackRun.TableRun.replay_opening_loop",
    "RustMachine.Native.StackRun.TableRun.OpenCertificate.computed",
    "RustMachine.Native.StackRun.TableRun.OpenCertificate.real",
    "RustMachine.Native.StackRun.TableRun.checked_opening",
    "RustMachine.Native.StackRun.TableRun.verified_opening",
    "RustMachine.Native.StackRun.Schedule.split_answers",
    "RustMachine.Native.StackRun.Schedule.singleton",
    "RustMachine.Native.StackRun.Schedule.answers_of",
    "RustMachine.Native.StackRun.Schedule.Prefix.answers",
    "RustMachine.Native.StackRun.Schedule.fresh",
    "RustMachine.Native.StackRun.Schedule.demand",
    "RustMachine.Native.StackRun.Schedule.Prefix.update",
    "RustMachine.Native.StackRun.Schedule.collect",
    "RustMachine.Native.StackRun.Schedule.next_key",
    "RustMachine.Native.StackRun.Schedule.finish",
    "RustMachine.Native.StackRun.OpenRun.program",
    "RustMachine.Native.StackRun.OpenRun.read_leaf",
    "RustMachine.Native.StackRun.OpenRun.read_all",
    "RustMachine.Native.StackRun.OpenRun.block_at",
    "RustMachine.Native.StackRun.OpenRun.keys",
    "RustMachine.Native.StackRun.OpenRun.independent",
    "RustMachine.Native.StackRun.OpenRun.outputs",
    "RustMachine.Native.StackRun.OpenRun.row_schedule",
    "RustMachine.Native.StackRun.OpenRun.schedule",
    "RustMachine.Native.StackRun.OpenRun.next",
    "RustMachine.Native.StackRun.OpenRun.next_leaf",
    "RustMachine.Native.StackRun.OpenRun.next_check",
    "RustMachine.Native.StackRun.OpenRun.result",
    "RustMachine.Native.StackRun.OpenRun.slots_checked",
    "RustMachine.Native.StackRun.OpenRun.positions",
    "RustMachine.Native.StackRun.OpenRun.positions_iff",
    "RustMachine.Native.StackRun.OpenRun.dead",
    "RustMachine.Native.StackRun.OpenRun.written",
    "RustMachine.Native.StackRun.OpenRun.located_ops",
    "RustMachine.Native.StackRun.OpenRun.increment",
    "RustMachine.Native.StackRun.OpenRun.lower_word",
    "RustMachine.Native.StackRun.OpenRun.read_word",
    "RustMachine.Native.StackRun.OpenRun.restored",
    "RustMachine.Native.StackRun.OpenRun.zero",
    "RustMachine.Native.StackRun.OpenRun.advance_counter",
    "RustMachine.Native.StackRun.OpenRun.length13",
    "RustMachine.Native.StackRun.OpenRun.length15",
    "RustMachine.Native.StackRun.OpenRun.length24",
    "RustMachine.Native.StackRun.OpenRun.length31",
    "RustMachine.Native.StackRun.OpenRun.length48",
    "RustMachine.Native.StackRun.OpenRun.length41",
    "RustMachine.Native.StackRun.OpenRun.present",
    "RustMachine.Native.StackRun.OpenRun.equal_counts",
    "RustMachine.Native.StackRun.OpenRun.more",
    "RustMachine.Native.StackRun.OpenRun.equal_width",
    "RustMachine.Native.StackRun.OpenRun.equal_processed",
    "RustMachine.Native.StackRun.OpenRun.bounded",
    "RustMachine.Native.StackRun.OpenRun.pinned",
    "RustMachine.Native.StackRun.OpenRun.counted",
    "RustMachine.Native.StackRun.OpenRun.history",
    "RustMachine.Native.StackRun.OpenRun.leaf_fields",
    "RustMachine.Native.StackRun.OpenRun.path_fields",
    "RustMachine.Native.StackRun.OpenRun.correct_tag",
    "RustMachine.Native.StackRun.OpenRun.success_tag",
    "RustMachine.Native.StackRun.OpenRun.full_count",
    "RustMachine.Native.StackRun.OpenRun.full_width",
    "RustMachine.Native.StackRun.OpenRun.saved",
    "RustMachine.Native.StackRun.OpenRun.required",
    "RustMachine.Native.StackRun.StackedRun.shifted",
    "RustMachine.Native.StackRun.StackedRun.child",
    "RustMachine.Native.StackRun.StackedRun.value",
    "RustMachine.Native.StackRun.StackedRun.params_unique",
    "RustMachine.Native.StackRun.StackedRun.decoded",
    "RustMachine.Native.StackRun.StackedRun.words",
    "RustMachine.Native.StackRun.SlotRun.words",
    "RustMachine.Native.StackRun.SlotRun.value",
    "RustMachine.Native.StackRun.RosterRun.args_eq",
    "RustMachine.Native.StackRun.RosterRun.captured",
    "RustMachine.Native.StackRun.RosterRun.words",
    "RustMachine.Native.StackRun.RosterRun.shifted",
    "RustMachine.Native.StackRun.RosterRun.at_index",
    "RustMachine.Native.StackRun.RosterRun.children",
    "RustMachine.Native.StackRun.RosterRun.value",
    "RustMachine.Native.StackRun.ManifestRun.words",
    "RustMachine.Native.StackRun.ManifestRun.arguments",
    "RustMachine.Native.StackRun.ManifestRun.child_input",
    "RustMachine.Native.StackRun.ManifestRun.digest_eq",
    "RustMachine.Native.StackRun.ManifestRun.output_eq",
    "RustMachine.Native.StackRun.ManifestRun.child",
    "RustMachine.Native.StackRun.ManifestRun.value",
    "RustMachine.Native.StackRun.UniformRun.words",
    "RustMachine.Native.StackRun.UniformRun.captured",
    "RustMachine.Native.StackRun.UniformRun.shifted",
    "RustMachine.Native.StackRun.UniformRun.children",
    "RustMachine.Native.StackRun.UniformRun.value",
    "RustMachine.Native.StackRun.GeometryRun.words",
    "RustMachine.Native.StackRun.GeometryRun.fits",
    "RustMachine.Native.StackRun.GeometryRun.captured",
    "RustMachine.Native.StackRun.GeometryRun.shifted",
    "RustMachine.Native.StackRun.GeometryRun.children",
    "RustMachine.Native.StackRun.GeometryRun.value",
    "RustMachine.Native.StackRun.UsedRun.args_eq",
    "RustMachine.Native.StackRun.UsedRun.words",
    "RustMachine.Native.StackRun.UsedRun.captured",
    "RustMachine.Native.StackRun.UsedRun.children",
    "RustMachine.Native.StackRun.UsedRun.value",
    "RustMachine.Native.StackRun.KeyRun.words",
    "RustMachine.Native.StackRun.KeyRun.captured",
    "RustMachine.Native.StackRun.KeyRun.presented_eq",
    "RustMachine.Native.StackRun.KeyRun.shifted",
    "RustMachine.Native.StackRun.KeyRun.children",
    "RustMachine.Native.StackRun.KeyRun.direct",
    "RustMachine.Native.StackRun.KeyRun.fixed_roots",
    "RustMachine.Native.StackRun.KeyRun.shifted_view",
    "RustMachine.Native.StackRun.KeyRun.forwarded",
    "RustMachine.Native.StackRun.KeyRun.oracles",
    "RustMachine.Native.StackRun.KeyRun.value",
    "RustMachine.Native.StackRun.OpenRun.Ready.next",
    "RustMachine.Native.StackRun.OpenRun.start",
    "RustMachine.Native.StackRun.OpenRun.same_receiver",
    "RustMachine.Native.StackRun.OpenRun.progress",
    "RustMachine.Native.StackRun.OpenRun.written_step",
    "RustMachine.Native.StackRun.OpenRun.edges",
    "RustMachine.Native.StackRun.OpenRun.returned",
    "RustMachine.Native.StackRun.OpenRun.procedure",
    "RustMachine.Native.StackRun.OpenRun.feed",
    "RustMachine.Native.StackRun.OpenRun.input_words",
    "RustMachine.Native.StackRun.OpenRun.leaf_args",
    "RustMachine.Native.StackRun.OpenRun.tree_input",
    "RustMachine.Native.StackRun.OpenRun.check_args",
    "RustMachine.Native.StackRun.OpenRun.at_leaf",
    "RustMachine.Native.StackRun.OpenRun.at_check",
    "RustMachine.Native.StackRun.OpenRun.leaf_digest",
    "RustMachine.Native.StackRun.OpenRun.offered",
    "RustMachine.Native.StackRun.OpenRun.parallel",
    "RustMachine.Native.StackRun.OpenRun.visit_return",
    "RustMachine.Native.StackRun.OpenRun.external",
    "RustMachine.Native.StackRun.OpenRun.calls",
    "RustMachine.Native.StackRun.StackedRun.verified",
    "RustMachine.Native.StackRun.StackedRun.unwatched",
    "RustMachine.Native.StackRun.StackedRun.separate",
    "RustMachine.Native.StackRun.StackedRun.reset_slot",
    "RustMachine.Native.StackRun.StackedRun.wrap_slot",
    "RustMachine.Native.StackRun.StackedRun.forwarded",
    "RustMachine.Native.StackRun.StackedRun.shared",
    "RustMachine.Native.StackRun.StackedRun.child_source",
    "RustMachine.Native.StackRun.StackedRun.return_source",
    "RustMachine.Native.StackRun.StackedRun.Earlier.more",
    "RustMachine.Native.StackRun.StackedRun.selected",
    "RustMachine.Native.StackRun.StackedRun.next",
    "RustMachine.Native.StackRun.StackedRun.idle",
    "RustMachine.Native.StackRun.StackedRun.feed",
    "RustMachine.Native.StackRun.StackedRun.carry",
    "RustMachine.Native.StackRun.StackedRun.set_local",
    "RustMachine.Native.StackRun.StackedRun.literal",
    "RustMachine.Native.StackRun.StackedRun.label_source",
    "RustMachine.Native.StackRun.StackedRun.recover",
    "RustMachine.Native.StackRun.StackedRun.done",
    "RustMachine.Native.StackRun.StackedRun.same_receiver",
    "RustMachine.Native.StackRun.StackedRun.edges",
    "RustMachine.Native.StackRun.StackedRun.incoming",
    "RustMachine.Native.StackRun.StackedRun.operands",
    "RustMachine.Native.StackRun.StackedRun.calls",
    "RustMachine.Native.StackRun.StackedRun.raw_call",
    "RustMachine.Native.StackRun.StackedRun.local_packet",
    "RustMachine.Native.StackRun.StackedRun.sink",
    "RustMachine.Native.StackRun.StackedRun.send",
    "RustMachine.Native.StackRun.StackedRun.send_tag",
    "RustMachine.Native.StackRun.StackedRun.create",
    "RustMachine.Native.StackRun.StackedRun.readable",
    "RustMachine.Native.StackRun.StackedRun.first_update",
    "RustMachine.Native.StackRun.StackedRun.absorb",
    "RustMachine.Native.StackRun.StackedRun.reset",
    "RustMachine.Native.StackRun.StackedRun.returned",
    "RustMachine.Native.StackRun.StackedRun.lower_free",
    "RustMachine.Native.StackRun.StackedRun.payload",
    "RustMachine.Native.StackRun.StackedRun.outside",
    "RustMachine.Native.StackRun.StackedRun.local_hash",
    "RustMachine.Native.StackRun.StackedRun.packet_ok",
    "RustMachine.Native.StackRun.StackedRun.observe",
    "RustMachine.Native.StackRun.StackedRun.matched",
    "RustMachine.Native.StackRun.StackedRun.update_view",
    "RustMachine.Native.StackRun.StackedRun.reset_view",
    "RustMachine.Native.StackRun.StackedRun.returned_visit",
    "RustMachine.Native.StackRun.StackedRun.label_after",
    "RustMachine.Native.StackRun.StackedRun.visit",
    "RustMachine.Native.StackRun.StackedRun.parallel",
    "RustMachine.Native.StackRun.StackedRun.external",
    "RustMachine.Native.StackRun.SlotRun.verified",
    "RustMachine.Native.StackRun.SlotRun.unwatched",
    "RustMachine.Native.StackRun.SlotRun.separate",
    "RustMachine.Native.StackRun.SlotRun.decoded",
    "RustMachine.Native.StackRun.SlotRun.driven",
    "RustMachine.Native.StackRun.SlotRun.compare",
    "RustMachine.Native.StackRun.SlotRun.compute",
    "RustMachine.Native.StackRun.SlotRun.literal",
    "RustMachine.Native.StackRun.SlotRun.label_source",
    "RustMachine.Native.StackRun.SlotRun.split_slots",
    "RustMachine.Native.StackRun.SlotRun.History.begin",
    "RustMachine.Native.StackRun.SlotRun.Pending.length",
    "RustMachine.Native.StackRun.SlotRun.Pending.more",
    "RustMachine.Native.StackRun.SlotRun.Pending.close",
    "RustMachine.Native.StackRun.SlotRun.History.marker",
    "RustMachine.Native.StackRun.SlotRun.selected",
    "RustMachine.Native.StackRun.SlotRun.next",
    "RustMachine.Native.StackRun.SlotRun.checked",
    "RustMachine.Native.StackRun.SlotRun.stationary",
    "RustMachine.Native.StackRun.SlotRun.set_local",
    "RustMachine.Native.StackRun.SlotRun.recover",
    "RustMachine.Native.StackRun.SlotRun.wrap_inj",
    "RustMachine.Native.StackRun.SlotRun.done",
    "RustMachine.Native.StackRun.SlotRun.same_receiver",
    "RustMachine.Native.StackRun.SlotRun.edges",
    "RustMachine.Native.StackRun.SlotRun.calls",
    "RustMachine.Native.StackRun.SlotRun.parallel",
    "RustMachine.Native.StackRun.SlotRun.lower_free",
    "RustMachine.Native.StackRun.SlotRun.digest_payload",
    "RustMachine.Native.StackRun.SlotRun.index_payload",
    "RustMachine.Native.StackRun.SlotRun.result_marker",
    "RustMachine.Native.StackRun.SlotRun.raw_call",
    "RustMachine.Native.StackRun.SlotRun.local_packet",
    "RustMachine.Native.StackRun.SlotRun.sink",
    "RustMachine.Native.StackRun.SlotRun.send",
    "RustMachine.Native.StackRun.SlotRun.send_tag",
    "RustMachine.Native.StackRun.SlotRun.create",
    "RustMachine.Native.StackRun.SlotRun.readable",
    "RustMachine.Native.StackRun.SlotRun.first_update",
    "RustMachine.Native.StackRun.SlotRun.absorb",
    "RustMachine.Native.StackRun.SlotRun.reset",
    "RustMachine.Native.StackRun.SlotRun.returned_visit",
    "RustMachine.Native.StackRun.SlotRun.label_after",
    "RustMachine.Native.StackRun.SlotRun.visit",
    "RustMachine.Native.StackRun.SlotRun.external",
    "RustMachine.Native.StackRun.RosterRun.ordered",
    "RustMachine.Native.StackRun.RosterRun.manifest_loop",
    "RustMachine.Native.StackRun.RosterRun.selection_loop",
    "RustMachine.Native.StackRun.RosterRun.params",
    "RustMachine.Native.StackRun.RosterRun.lookup_zip",
    "RustMachine.Native.StackRun.RosterRun.lookup_context",
    "RustMachine.Native.StackRun.RosterRun.assembled",
    "RustMachine.Native.StackRun.RosterRun.presented_eq",
    "RustMachine.Native.StackRun.RosterRun.manifest",
    "RustMachine.Native.StackRun.RosterRun.selected_contexts",
    "RustMachine.Native.StackRun.RosterRun.compute",
    "RustMachine.Native.StackRun.RosterRun.decode",
    "RustMachine.Native.StackRun.RosterRun.length",
    "RustMachine.Native.StackRun.RosterRun.payload",
    "RustMachine.Native.StackRun.RosterRun.more",
    "RustMachine.Native.StackRun.RosterRun.same_receiver",
    "RustMachine.Native.StackRun.RosterRun.demand",
    "RustMachine.Native.StackRun.RosterRun.lower_word",
    "RustMachine.Native.StackRun.RosterRun.verified",
    "RustMachine.Native.StackRun.RosterRun.position",
    "RustMachine.Native.StackRun.RosterRun.separate",
    "RustMachine.Native.StackRun.RosterRun.assigned_flag",
    "RustMachine.Native.StackRun.RosterRun.tested",
    "RustMachine.Native.StackRun.RosterRun.written",
    "RustMachine.Native.StackRun.RosterRun.selected",
    "RustMachine.Native.StackRun.RosterRun.next",
    "RustMachine.Native.StackRun.RosterRun.checked",
    "RustMachine.Native.StackRun.RosterRun.old",
    "RustMachine.Native.StackRun.RosterRun.past",
    "RustMachine.Native.StackRun.RosterRun.stationary",
    "RustMachine.Native.StackRun.RosterRun.set_local",
    "RustMachine.Native.StackRun.RosterRun.recover",
    "RustMachine.Native.StackRun.RosterRun.done",
    "RustMachine.Native.StackRun.RosterRun.edges",
    "RustMachine.Native.StackRun.RosterRun.lower_free",
    "RustMachine.Native.StackRun.RosterRun.supplied",
    "RustMachine.Native.StackRun.RosterRun.operands",
    "RustMachine.Native.StackRun.RosterRun.result_marker",
    "RustMachine.Native.StackRun.RosterRun.child_input",
    "RustMachine.Native.StackRun.RosterRun.child_output",
    "RustMachine.Native.StackRun.RosterRun.dispatch",
    "RustMachine.Native.StackRun.RosterRun.pack",
    "RustMachine.Native.StackRun.RosterRun.called",
    "RustMachine.Native.StackRun.RosterRun.before_call",
    "RustMachine.Native.StackRun.RosterRun.recorded",
    "RustMachine.Native.StackRun.RosterRun.calls",
    "RustMachine.Native.StackRun.RosterRun.parallel",
    "RustMachine.Native.StackRun.RosterRun.external",
    "RustMachine.Native.StackRun.ManifestRun.verified",
    "RustMachine.Native.StackRun.ManifestRun.unwatched",
    "RustMachine.Native.StackRun.ManifestRun.separate",
    "RustMachine.Native.StackRun.ManifestRun.increment",
    "RustMachine.Native.StackRun.ManifestRun.lower_word",
    "RustMachine.Native.StackRun.ManifestRun.read_word",
    "RustMachine.Native.StackRun.ManifestRun.guard0",
    "RustMachine.Native.StackRun.ManifestRun.guard1",
    "RustMachine.Native.StackRun.ManifestRun.guard2",
    "RustMachine.Native.StackRun.ManifestRun.guard3",
    "RustMachine.Native.StackRun.ManifestRun.direct",
    "RustMachine.Native.StackRun.ManifestRun.nested",
    "RustMachine.Native.StackRun.ManifestRun.indexed",
    "RustMachine.Native.StackRun.ManifestRun.shared",
    "RustMachine.Native.StackRun.ManifestRun.item0",
    "RustMachine.Native.StackRun.ManifestRun.item1",
    "RustMachine.Native.StackRun.ManifestRun.item2",
    "RustMachine.Native.StackRun.ManifestRun.item3",
    "RustMachine.Native.StackRun.ManifestRun.item4",
    "RustMachine.Native.StackRun.ManifestRun.item5",
    "RustMachine.Native.StackRun.ManifestRun.item6",
    "RustMachine.Native.StackRun.ManifestRun.item7",
    "RustMachine.Native.StackRun.ManifestRun.item8",
    "RustMachine.Native.StackRun.ManifestRun.item9",
    "RustMachine.Native.StackRun.ManifestRun.item10",
    "RustMachine.Native.StackRun.ManifestRun.item11",
    "RustMachine.Native.StackRun.ManifestRun.item12",
    "RustMachine.Native.StackRun.ManifestRun.item13",
    "RustMachine.Native.StackRun.ManifestRun.item14",
    "RustMachine.Native.StackRun.ManifestRun.item15",
    "RustMachine.Native.StackRun.ManifestRun.item16",
    "RustMachine.Native.StackRun.ManifestRun.fields",
    "RustMachine.Native.StackRun.ManifestRun.aggregate",
    "RustMachine.Native.StackRun.ManifestRun.slice",
    "RustMachine.Native.StackRun.ManifestRun.saved",
    "RustMachine.Native.StackRun.ManifestRun.selected",
    "RustMachine.Native.StackRun.ManifestRun.next",
    "RustMachine.Native.StackRun.ManifestRun.map_error",
    "RustMachine.Native.StackRun.ManifestRun.set_local",
    "RustMachine.Native.StackRun.ManifestRun.incoming",
    "RustMachine.Native.StackRun.ManifestRun.operands",
    "RustMachine.Native.StackRun.ManifestRun.presented",
    "RustMachine.Native.StackRun.ManifestRun.outcome",
    "RustMachine.Native.StackRun.ManifestRun.same_receiver",
    "RustMachine.Native.StackRun.ManifestRun.received",
    "RustMachine.Native.StackRun.ManifestRun.recover",
    "RustMachine.Native.StackRun.ManifestRun.done",
    "RustMachine.Native.StackRun.ManifestRun.edges",
    "RustMachine.Native.StackRun.ManifestRun.calls",
    "RustMachine.Native.StackRun.ManifestRun.parallel",
    "RustMachine.Native.StackRun.ManifestRun.return_source",
    "RustMachine.Native.StackRun.ManifestRun.returned",
    "RustMachine.Native.StackRun.ManifestRun.external",
    "RustMachine.Native.StackRun.UniformRun.lower_word",
    "RustMachine.Native.StackRun.UniformRun.required",
    "RustMachine.Native.StackRun.UniformRun.read_word",
    "RustMachine.Native.StackRun.UniformRun.verified",
    "RustMachine.Native.StackRun.UniformRun.position",
    "RustMachine.Native.StackRun.UniformRun.separate",
    "RustMachine.Native.StackRun.UniformRun.assigned_flag",
    "RustMachine.Native.StackRun.UniformRun.assigned_ne",
    "RustMachine.Native.StackRun.UniformRun.tested",
    "RustMachine.Native.StackRun.UniformRun.compared",
    "RustMachine.Native.StackRun.UniformRun.written",
    "RustMachine.Native.StackRun.UniformRun.checked",
    "RustMachine.Native.StackRun.UniformRun.old",
    "RustMachine.Native.StackRun.UniformRun.past",
    "RustMachine.Native.StackRun.UniformRun.stationary",
    "RustMachine.Native.StackRun.UniformRun.at_block",
    "RustMachine.Native.StackRun.UniformRun.special2",
    "RustMachine.Native.StackRun.UniformRun.selected_end",
    "RustMachine.Native.StackRun.UniformRun.next",
    "RustMachine.Native.StackRun.UniformRun.lit0",
    "RustMachine.Native.StackRun.UniformRun.test0",
    "RustMachine.Native.StackRun.UniformRun.lit1",
    "RustMachine.Native.StackRun.UniformRun.test1",
    "RustMachine.Native.StackRun.UniformRun.lit2",
    "RustMachine.Native.StackRun.UniformRun.test2",
    "RustMachine.Native.StackRun.UniformRun.lit3",
    "RustMachine.Native.StackRun.UniformRun.test3",
    "RustMachine.Native.StackRun.UniformRun.special0",
    "RustMachine.Native.StackRun.UniformRun.set_local",
    "RustMachine.Native.StackRun.UniformRun.increment",
    "RustMachine.Native.StackRun.UniformRun.copied",
    "RustMachine.Native.StackRun.UniformRun.shared",
    "RustMachine.Native.StackRun.UniformRun.anchor_slot",
    "RustMachine.Native.StackRun.UniformRun.nonzero",
    "RustMachine.Native.StackRun.UniformRun.same_receiver",
    "RustMachine.Native.StackRun.UniformRun.recover",
    "RustMachine.Native.StackRun.UniformRun.done",
    "RustMachine.Native.StackRun.UniformRun.edges",
    "RustMachine.Native.StackRun.UniformRun.dispatch",
    "RustMachine.Native.StackRun.UniformRun.call_pos",
    "RustMachine.Native.StackRun.UniformRun.anchor_field",
    "RustMachine.Native.StackRun.UniformRun.item_field",
    "RustMachine.Native.StackRun.UniformRun.lower_free",
    "RustMachine.Native.StackRun.UniformRun.pack",
    "RustMachine.Native.StackRun.UniformRun.arguments",
    "RustMachine.Native.StackRun.UniformRun.result_marker",
    "RustMachine.Native.StackRun.UniformRun.sent",
    "RustMachine.Native.StackRun.UniformRun.member",
    "RustMachine.Native.StackRun.UniformRun.typed_args",
    "RustMachine.Native.StackRun.UniformRun.child_input",
    "RustMachine.Native.StackRun.UniformRun.called",
    "RustMachine.Native.StackRun.UniformRun.after_call",
    "RustMachine.Native.StackRun.UniformRun.recorded",
    "RustMachine.Native.StackRun.UniformRun.calls",
    "RustMachine.Native.StackRun.UniformRun.parallel",
    "RustMachine.Native.StackRun.UniformRun.external",
    "RustMachine.Native.StackRun.UniformRun.main_input",
    "RustMachine.Native.StackRun.UniformRun.stage_input",
    "RustMachine.Native.StackRun.UniformRun.equal",
    "RustMachine.Native.StackRun.UniformRun.manifest_hashes",
    "RustMachine.Native.StackRun.UniformRun.stage_hashes",
    "RustMachine.Native.StackRun.GeometryRun.lower_word",
    "RustMachine.Native.StackRun.GeometryRun.required",
    "RustMachine.Native.StackRun.GeometryRun.read_word",
    "RustMachine.Native.StackRun.GeometryRun.verified",
    "RustMachine.Native.StackRun.GeometryRun.position",
    "RustMachine.Native.StackRun.GeometryRun.separate",
    "RustMachine.Native.StackRun.GeometryRun.at_block",
    "RustMachine.Native.StackRun.GeometryRun.at_last",
    "RustMachine.Native.StackRun.GeometryRun.tested",
    "RustMachine.Native.StackRun.GeometryRun.arrived0",
    "RustMachine.Native.StackRun.GeometryRun.arrived2",
    "RustMachine.Native.StackRun.GeometryRun.arrived28",
    "RustMachine.Native.StackRun.GeometryRun.arrived29",
    "RustMachine.Native.StackRun.GeometryRun.arrived33",
    "RustMachine.Native.StackRun.GeometryRun.arrived35",
    "RustMachine.Native.StackRun.GeometryRun.unpack29",
    "RustMachine.Native.StackRun.GeometryRun.unpack31",
    "RustMachine.Native.StackRun.GeometryRun.written",
    "RustMachine.Native.StackRun.GeometryRun.checked",
    "RustMachine.Native.StackRun.GeometryRun.old",
    "RustMachine.Native.StackRun.GeometryRun.past",
    "RustMachine.Native.StackRun.GeometryRun.stationary",
    "RustMachine.Native.StackRun.GeometryRun.set_3",
    "RustMachine.Native.StackRun.GeometryRun.set_7",
    "RustMachine.Native.StackRun.GeometryRun.set_25",
    "RustMachine.Native.StackRun.GeometryRun.set_29",
    "RustMachine.Native.StackRun.GeometryRun.set_31",
    "RustMachine.Native.StackRun.GeometryRun.set_37",
    "RustMachine.Native.StackRun.GeometryRun.set_41",
    "RustMachine.Native.StackRun.GeometryRun.set_43",
    "RustMachine.Native.StackRun.GeometryRun.set_48",
    "RustMachine.Native.StackRun.GeometryRun.set_36",
    "RustMachine.Native.StackRun.GeometryRun.Known.scalar_eq",
    "RustMachine.Native.StackRun.GeometryRun.remainder",
    "RustMachine.Native.StackRun.GeometryRun.parity",
    "RustMachine.Native.StackRun.GeometryRun.exact_width",
    "RustMachine.Native.StackRun.GeometryRun.nonempty",
    "RustMachine.Native.StackRun.GeometryRun.bounded_width",
    "RustMachine.Native.StackRun.GeometryRun.matches_count",
    "RustMachine.Native.StackRun.GeometryRun.update",
    "RustMachine.Native.StackRun.GeometryRun.selected_end",
    "RustMachine.Native.StackRun.GeometryRun.next",
    "RustMachine.Native.StackRun.GeometryRun.set_local",
    "RustMachine.Native.StackRun.GeometryRun.same_receiver",
    "RustMachine.Native.StackRun.GeometryRun.recover",
    "RustMachine.Native.StackRun.GeometryRun.done",
    "RustMachine.Native.StackRun.GeometryRun.edges",
    "RustMachine.Native.StackRun.GeometryRun.dispatch",
    "RustMachine.Native.StackRun.GeometryRun.call_pos",
    "RustMachine.Native.StackRun.GeometryRun.item_field",
    "RustMachine.Native.StackRun.GeometryRun.lower_free",
    "RustMachine.Native.StackRun.GeometryRun.pack",
    "RustMachine.Native.StackRun.GeometryRun.arguments",
    "RustMachine.Native.StackRun.GeometryRun.result_marker",
    "RustMachine.Native.StackRun.GeometryRun.sent",
    "RustMachine.Native.StackRun.GeometryRun.typed_args",
    "RustMachine.Native.StackRun.GeometryRun.child_input",
    "RustMachine.Native.StackRun.GeometryRun.called",
    "RustMachine.Native.StackRun.GeometryRun.recorded",
    "RustMachine.Native.StackRun.GeometryRun.calls",
    "RustMachine.Native.StackRun.GeometryRun.parallel",
    "RustMachine.Native.StackRun.GeometryRun.external",
    "RustMachine.Native.StackRun.GeometryRun.compatible",
    "RustMachine.Native.StackRun.GeometryRun.profile_input",
    "RustMachine.Native.StackRun.GeometryRun.profile_hashes",
    "RustMachine.Native.StackRun.UsedRun.reduced",
    "RustMachine.Native.StackRun.UsedRun.same_word",
    "RustMachine.Native.StackRun.UsedRun.read_at",
    "RustMachine.Native.StackRun.UsedRun.canonical_loop",
    "RustMachine.Native.StackRun.UsedRun.consistent",
    "RustMachine.Native.StackRun.UsedRun.rows",
    "RustMachine.Native.StackRun.UsedRun.representative_loop",
    "RustMachine.Native.StackRun.UsedRun.representative",
    "RustMachine.Native.StackRun.UsedRun.Routed.roots",
    "RustMachine.Native.StackRun.UsedRun.pushed",
    "RustMachine.Native.StackRun.UsedRun.same_digest",
    "RustMachine.Native.StackRun.UsedRun.seen",
    "RustMachine.Native.StackRun.UsedRun.iteration",
    "RustMachine.Native.StackRun.UsedRun.finish",
    "RustMachine.Native.StackRun.UsedRun.loop_run",
    "RustMachine.Native.StackRun.UsedRun.selected",
    "RustMachine.Native.StackRun.UsedRun.full",
    "RustMachine.Native.StackRun.UsedRun.params",
    "RustMachine.Native.StackRun.UsedRun.advance_list",
    "RustMachine.Native.StackRun.UsedRun.active_at",
    "RustMachine.Native.StackRun.UsedRun.payload",
    "RustMachine.Native.StackRun.UsedRun.length_eq",
    "RustMachine.Native.StackRun.UsedRun.routed",
    "RustMachine.Native.StackRun.UsedRun.via_calls",
    "RustMachine.Native.StackRun.UsedRun.aliases",
    "RustMachine.Native.StackRun.UsedRun.compute",
    "RustMachine.Native.StackRun.UsedRun.lower_word",
    "RustMachine.Native.StackRun.UsedRun.required",
    "RustMachine.Native.StackRun.UsedRun.read_word",
    "RustMachine.Native.StackRun.UsedRun.verified",
    "RustMachine.Native.StackRun.UsedRun.position",
    "RustMachine.Native.StackRun.UsedRun.separate",
    "RustMachine.Native.StackRun.UsedRun.at_block",
    "RustMachine.Native.StackRun.UsedRun.at_last",
    "RustMachine.Native.StackRun.UsedRun.arrived9",
    "RustMachine.Native.StackRun.UsedRun.arrived11",
    "RustMachine.Native.StackRun.UsedRun.arrived31",
    "RustMachine.Native.StackRun.UsedRun.arrived39",
    "RustMachine.Native.StackRun.UsedRun.arrived49",
    "RustMachine.Native.StackRun.UsedRun.unpack5",
    "RustMachine.Native.StackRun.UsedRun.unpack15",
    "RustMachine.Native.StackRun.UsedRun.unpack19",
    "RustMachine.Native.StackRun.UsedRun.unpack38",
    "RustMachine.Native.StackRun.UsedRun.unpack48",
    "RustMachine.Native.StackRun.UsedRun.unpack55",
    "RustMachine.Native.StackRun.UsedRun.unpack62",
    "RustMachine.Native.StackRun.UsedRun.unpack17",
    "RustMachine.Native.StackRun.UsedRun.written",
    "RustMachine.Native.StackRun.UsedRun.checked",
    "RustMachine.Native.StackRun.UsedRun.old",
    "RustMachine.Native.StackRun.UsedRun.past",
    "RustMachine.Native.StackRun.UsedRun.stationary",
    "RustMachine.Native.StackRun.UsedRun.set_5",
    "RustMachine.Native.StackRun.UsedRun.set_11",
    "RustMachine.Native.StackRun.UsedRun.set_71",
    "RustMachine.Native.StackRun.UsedRun.set_15",
    "RustMachine.Native.StackRun.UsedRun.set_19",
    "RustMachine.Native.StackRun.UsedRun.set_17",
    "RustMachine.Native.StackRun.UsedRun.set_32",
    "RustMachine.Native.StackRun.UsedRun.set_38",
    "RustMachine.Native.StackRun.UsedRun.set_40",
    "RustMachine.Native.StackRun.UsedRun.set_48",
    "RustMachine.Native.StackRun.UsedRun.set_55",
    "RustMachine.Native.StackRun.UsedRun.set_62",
    "RustMachine.Native.StackRun.UsedRun.set_49",
    "RustMachine.Native.StackRun.UsedRun.Known.scalar_eq",
    "RustMachine.Native.StackRun.UsedRun.check_20",
    "RustMachine.Native.StackRun.UsedRun.check_70",
    "RustMachine.Native.StackRun.UsedRun.check_56",
    "RustMachine.Native.StackRun.UsedRun.check_63",
    "RustMachine.Native.StackRun.UsedRun.install",
    "RustMachine.Native.StackRun.UsedRun.update",
    "RustMachine.Native.StackRun.UsedRun.set_local",
    "RustMachine.Native.StackRun.UsedRun.advance_history",
    "RustMachine.Native.StackRun.UsedRun.skip_history",
    "RustMachine.Native.StackRun.UsedRun.anchor_eq",
    "RustMachine.Native.StackRun.UsedRun.skip_anchor",
    "RustMachine.Native.StackRun.UsedRun.Known.keep",
    "RustMachine.Native.StackRun.UsedRun.end_pos",
    "RustMachine.Native.StackRun.UsedRun.selected_end",
    "RustMachine.Native.StackRun.UsedRun.next",
    "RustMachine.Native.StackRun.UsedRun.decode",
    "RustMachine.Native.StackRun.UsedRun.same_receiver",
    "RustMachine.Native.StackRun.UsedRun.recover",
    "RustMachine.Native.StackRun.UsedRun.exact_value",
    "RustMachine.Native.StackRun.UsedRun.done",
    "RustMachine.Native.StackRun.UsedRun.edges",
    "RustMachine.Native.StackRun.UsedRun.lower_free",
    "RustMachine.Native.StackRun.UsedRun.supplied",
    "RustMachine.Native.StackRun.UsedRun.operands",
    "RustMachine.Native.StackRun.UsedRun.result_marker",
    "RustMachine.Native.StackRun.UsedRun.dispatch",
    "RustMachine.Native.StackRun.UsedRun.pack",
    "RustMachine.Native.StackRun.UsedRun.called",
    "RustMachine.Native.StackRun.UsedRun.chosen",
    "RustMachine.Native.StackRun.UsedRun.recorded",
    "RustMachine.Native.StackRun.UsedRun.calls",
    "RustMachine.Native.StackRun.UsedRun.parallel",
    "RustMachine.Native.StackRun.UsedRun.external",
    "RustMachine.Native.StackRun.KeyRun.lower_word",
    "RustMachine.Native.StackRun.KeyRun.required",
    "RustMachine.Native.StackRun.KeyRun.verified",
    "RustMachine.Native.StackRun.KeyRun.position",
    "RustMachine.Native.StackRun.KeyRun.separate",
    "RustMachine.Native.StackRun.KeyRun.assigned_ne",
    "RustMachine.Native.StackRun.KeyRun.at_block",
    "RustMachine.Native.StackRun.KeyRun.at_last",
    "RustMachine.Native.StackRun.KeyRun.compared",
    "RustMachine.Native.StackRun.KeyRun.written",
    "RustMachine.Native.StackRun.KeyRun.checked",
    "RustMachine.Native.StackRun.KeyRun.old",
    "RustMachine.Native.StackRun.KeyRun.saved",
    "RustMachine.Native.StackRun.KeyRun.stable",
    "RustMachine.Native.StackRun.KeyRun.stationary",
    "RustMachine.Native.StackRun.KeyRun.shared",
    "RustMachine.Native.StackRun.KeyRun.projected",
    "RustMachine.Native.StackRun.KeyRun.deref",
    "RustMachine.Native.StackRun.KeyRun.mapped",
    "RustMachine.Native.StackRun.KeyRun.accepted",
    "RustMachine.Native.StackRun.KeyRun.special_br",
    "RustMachine.Native.StackRun.KeyRun.special_br_outer",
    "RustMachine.Native.StackRun.KeyRun.special_ks",
    "RustMachine.Native.StackRun.KeyRun.special_ks_outer",
    "RustMachine.Native.StackRun.KeyRun.set_local",
    "RustMachine.Native.StackRun.KeyRun.selected_end",
    "RustMachine.Native.StackRun.KeyRun.next",
    "RustMachine.Native.StackRun.KeyRun.same_receiver",
    "RustMachine.Native.StackRun.KeyRun.recover",
    "RustMachine.Native.StackRun.KeyRun.done",
    "RustMachine.Native.StackRun.KeyRun.advance",
    "RustMachine.Native.StackRun.KeyRun.edges",
    "RustMachine.Native.StackRun.KeyRun.columns_loop",
    "RustMachine.Native.StackRun.KeyRun.columns",
    "RustMachine.Native.StackRun.KeyRun.spec",
    "RustMachine.Native.StackRun.KeyRun.operations",
    "RustMachine.Native.StackRun.KeyRun.local_results",
    "RustMachine.Native.StackRun.KeyRun.operation",
    "RustMachine.Native.StackRun.KeyRun.dispatch",
    "RustMachine.Native.StackRun.KeyRun.invokes",
    "RustMachine.Native.StackRun.KeyRun.visits",
    "RustMachine.Native.StackRun.KeyRun.pack",
    "RustMachine.Native.StackRun.KeyRun.called",
    "RustMachine.Native.StackRun.KeyRun.lower_free",
    "RustMachine.Native.StackRun.KeyRun.supplied",
    "RustMachine.Native.StackRun.KeyRun.key_visit",
    "RustMachine.Native.StackRun.KeyRun.result_marker",
    "RustMachine.Native.StackRun.KeyRun.recorded",
    "RustMachine.Native.StackRun.KeyRun.child_frame",
    "RustMachine.Native.StackRun.KeyRun.calls",
    "RustMachine.Native.StackRun.KeyRun.parallel",
    "RustMachine.Native.StackRun.KeyRun.request_eq",
    "RustMachine.Native.StackRun.KeyRun.identify",
    "RustMachine.Native.StackRun.KeyRun.observed",
    "RustMachine.Native.StackRun.KeyRun.external",
    "RustMachine.Native.StackRun.TableRun.plain_context_execution",
    "RustMachine.Native.StackRun.TableRun.lift_context_execution",
    "RustMachine.Native.StackRun.NodeRun.calls", "RustMachine.Native.StackRun.NodeRun.parallel",
    "RustMachine.Native.StackRun.NodeRun.external",
    "RustMachine.Native.StackRun.NodeRun.guard_off",
    "RustMachine.Native.StackRun.NodeRun.at_return", "RustMachine.Native.StackRun.NodeRun.visit",
    "RustMachine.Native.StackRun.NodeRun.create", "RustMachine.Native.StackRun.NodeRun.absorb",
    "RustMachine.Native.StackRun.NodeRun.reset",
    "RustMachine.Native.StackRun.NodeRun.header_slice",
    "RustMachine.Native.StackRun.NodeRun.raw_call",
    "RustMachine.Native.StackRun.NodeRun.operands", "RustMachine.Native.StackRun.NodeRun.sink",
    "RustMachine.Native.StackRun.NodeRun.send", "RustMachine.Native.StackRun.NodeRun.returned",
    "RustMachine.Native.StackRun.NodeRun.packet_ok",
    "RustMachine.Native.StackRun.NodeRun.observe", "RustMachine.Native.StackRun.NodeRun.matched",
    "RustMachine.Native.StackRun.NodeRun.update_view",
    "RustMachine.Native.StackRun.NodeRun.reset_view",
    "RustMachine.Native.StackRun.NodeRun.recover",
    "RustMachine.Native.StackRun.NodeRun.digest_method",
    "RustMachine.Native.StackRun.NodeRun.done",
    "RustMachine.Native.StackRun.NodeRun.same_receiver",
    "RustMachine.Native.StackRun.NodeRun.edges",
    "RustMachine.Native.StackRun.NodeRun.verified",
    "RustMachine.Native.StackRun.NodeRun.unwatched",
    "RustMachine.Native.StackRun.NodeRun.separate",
    "RustMachine.Native.StackRun.NodeRun.lower_word",
    "RustMachine.Native.StackRun.NodeRun.read_word",
    "RustMachine.Native.StackRun.NodeRun.Guarded.guards",
    "RustMachine.Native.StackRun.NodeRun.no_guard",
    "RustMachine.Native.StackRun.NodeRun.put_guard",
    "RustMachine.Native.StackRun.node_output",
    "RustMachine.Native.StackRun.NodeRun.NodeInput.packets",
    "RustMachine.Native.StackRun.NodeRun.flatten", "RustMachine.Native.StackRun.NodeRun.reader",
    "RustMachine.Native.StackRun.NodeRun.node_result",
    "RustMachine.Native.StackRun.NodeRun.NodeInput.words",
    "RustMachine.Native.StackRun.NodeRun.index_byte",
    "RustMachine.Native.StackRun.NodeRun.recorded",
    "RustMachine.Native.StackRun.NodeRun.NodeInput.node",
    "RustMachine.Native.StackRun.fixed_rules",
    "RustMachine.Native.StackRun.parameter_rules",
    "RustMachine.Native.StackRun.binding_rules",
    "RustMachine.Native.StackRun.roots_rules",
    "RustMachine.Native.StackRun.bulk_rules",
    "RustMachine.Native.StackRun.open_rules",
    "RustMachine.Native.StackRun.stacked_rules",
    "RustMachine.Native.StackRun.slot_rules",
    "RustMachine.Native.StackRun.roster_rules",
    "RustMachine.Native.StackRun.manifest_rules",
    "RustMachine.Native.StackRun.uniform_rules",
    "RustMachine.Native.StackRun.geometry_rules",
    "RustMachine.Native.StackRun.used_rules",
    "RustMachine.Native.StackRun.key_rules",
    "RustMachine.Native.StackRun.TableRun.roots_words",
    "RustMachine.Native.StackRun.TableRun.recorded_roots",
    "RustMachine.Native.StackRun.TableRun.checked_roots",
    "RustMachine.Native.StackRun.TableRun.bulk_words",
    "RustMachine.Native.StackRun.TableRun.recorded_bulk",
    "RustMachine.Native.StackRun.TableRun.bulk_execution",
    "RustMachine.Native.StackRun.TableRun.opening_words",
    "RustMachine.Native.StackRun.TableRun.recorded_opening",
    "RustMachine.Native.StackRun.TableRun.opening_execution",
    "RustMachine.Native.StackRun.TableRun.authenticated_execution",
    "RustMachine.Native.StackRun.TableRun.stacked_context_execution",
    "RustMachine.Native.StackRun.TableRun.slot_execution",
    "RustMachine.Native.StackRun.TableRun.roster_execution",
    "RustMachine.Native.StackRun.TableRun.manifest_execution",
    "RustMachine.Native.StackRun.TableRun.uniform_execution",
    "RustMachine.Native.StackRun.TableRun.manifest_uniform",
    "RustMachine.Native.StackRun.TableRun.geometry_execution",
    "RustMachine.Native.StackRun.TableRun.used_execution",
    "RustMachine.Native.StackRun.TableRun.key_execution",
    "RustMachine.Native.StackRun.matrix_rules",
    "RustMachine.Native.StackRun.BindingRun.increment",
    "RustMachine.Native.StackRun.BindingRun.finish",
    "RustMachine.Native.StackRun.BindingRun.verified",
    "RustMachine.Native.StackRun.BindingRun.written",
    "RustMachine.Native.StackRun.BindingRun.tag147_0",
    "RustMachine.Native.StackRun.BindingRun.tag147_1",
    "RustMachine.Native.StackRun.BindingRun.tag160_0",
    "RustMachine.Native.StackRun.BindingRun.tag160_1",
    "RustMachine.Native.StackRun.BindingRun.recover",
    "RustMachine.Native.StackRun.BindingRun.output",
    "RustMachine.Native.StackRun.BindingRun.same_receiver",
    "RustMachine.Native.StackRun.BindingRun.done",
    "RustMachine.Native.StackRun.BindingRun.agrees",
    "RustMachine.Native.StackRun.BindingRun.bypass",
    "RustMachine.Native.StackRun.BindingRun.progress",
    "RustMachine.Native.StackRun.BindingRun.edges",
    "RustMachine.Native.StackRun.BindingRun.visit_return",
    "RustMachine.Native.StackRun.BindingRun.parallel",
    "RustMachine.Native.StackRun.BindingRun.packet",
    "RustMachine.Native.StackRun.BindingRun.external",
    "RustMachine.Native.StackRun.BindingRun.plain_tuple",
    "RustMachine.Native.StackRun.BindingRun.single_tuple",
    "RustMachine.Native.StackRun.BindingRun.group_tuple",
    "RustMachine.Native.StackRun.BindingRun.plain_refs",
    "RustMachine.Native.StackRun.BindingRun.single_refs",
    "RustMachine.Native.StackRun.BindingRun.group_refs",
    "RustMachine.Native.StackRun.BindingRun.root_words",
    "RustMachine.Native.StackRun.BindingRun.root_args",
    "RustMachine.Native.StackRun.BindingRun.relay_source",
    "RustMachine.Native.StackRun.BindingRun.relay",
    "RustMachine.Native.StackRun.BindingRun.shared",
    "RustMachine.Native.StackRun.BindingRun.closure7",
    "RustMachine.Native.StackRun.BindingRun.closure8",
    "RustMachine.Native.StackRun.BindingRun.plain_call",
    "RustMachine.Native.StackRun.BindingRun.single_call",
    "RustMachine.Native.StackRun.BindingRun.group_call",
    "RustMachine.Native.StackRun.BindingRun.every_call",
    "RustMachine.Native.StackRun.BindingRun.top",
    "RustMachine.Native.StackRun.BindingRun.written_digest",
    "RustMachine.Native.StackRun.BindingRun.calls",
    "RustMachine.Native.StackRun.FixedRun.calls",
    "RustMachine.Native.StackRun.FixedRun.parallel",
    "RustMachine.Native.StackRun.FixedRun.external",
    "RustMachine.Native.StackRun.FixedRun.recover",
    "RustMachine.Native.StackRun.ParameterRun.verified",
    "RustMachine.Native.StackRun.ParameterRun.unwatched",
    "RustMachine.Native.StackRun.ParameterRun.tagged",
    "RustMachine.Native.StackRun.ParameterRun.separate",
    "RustMachine.Native.StackRun.ParameterRun.captured_slice",
    "RustMachine.Native.StackRun.ParameterRun.transferred",
    "RustMachine.Native.StackRun.ParameterRun.returns",
    "RustMachine.Native.StackRun.ParameterRun.initial",
    "RustMachine.Native.StackRun.ParameterRun.done",
    "RustMachine.Native.StackRun.ParameterRun.same_receiver",
    "RustMachine.Native.StackRun.ParameterRun.edges",
    "RustMachine.Native.StackRun.ParameterRun.at_result",
    "RustMachine.Native.StackRun.ParameterRun.keep_result",
    "RustMachine.Native.StackRun.ParameterRun.lower_word",
    "RustMachine.Native.StackRun.ParameterRun.passed_word",
    "RustMachine.Native.StackRun.ParameterRun.record_tags",
    "RustMachine.Native.StackRun.ParameterRun.write_tag",
    "RustMachine.Native.StackRun.ParameterRun.unwrap",
    "RustMachine.Native.StackRun.ParameterRun.store_self",
    "RustMachine.Native.StackRun.ParameterRun.raw_call",
    "RustMachine.Native.StackRun.ParameterRun.operands",
    "RustMachine.Native.StackRun.ParameterRun.sink",
    "RustMachine.Native.StackRun.ParameterRun.send",
    "RustMachine.Native.StackRun.ParameterRun.returned",
    "RustMachine.Native.StackRun.ParameterRun.reset_run",
    "RustMachine.Native.StackRun.ParameterRun.create",
    "RustMachine.Native.StackRun.ParameterRun.absorb",
    "RustMachine.Native.StackRun.ParameterRun.reset",
    "RustMachine.Native.StackRun.ParameterRun.packet_ok",
    "RustMachine.Native.StackRun.ParameterRun.observe",
    "RustMachine.Native.StackRun.ParameterRun.matched",
    "RustMachine.Native.StackRun.ParameterRun.update_view",
    "RustMachine.Native.StackRun.ParameterRun.reset_view",
    "RustMachine.Native.StackRun.ParameterRun.guard_off",
    "RustMachine.Native.StackRun.ParameterRun.sent",
    "RustMachine.Native.StackRun.ParameterRun.at_return",
    "RustMachine.Native.StackRun.ParameterRun.visit",
    "RustMachine.Native.StackRun.ParameterRun.calls",
    "RustMachine.Native.StackRun.ParameterRun.parallel",
    "RustMachine.Native.StackRun.ParameterRun.external",
    "RustMachine.Native.StackRun.ParameterRun.recover",
    "RustMachine.Native.StackRun.MatrixRun.source",
    "RustMachine.Native.StackRun.MatrixRun.child_input",
    "RustMachine.Native.StackRun.MatrixRun.operands",
    "RustMachine.Native.StackRun.MatrixRun.returned",
    "RustMachine.Native.StackRun.MatrixRun.recover",
    "RustMachine.Native.StackRun.MatrixRun.done",
    "RustMachine.Native.StackRun.MatrixRun.same_receiver",
    "RustMachine.Native.StackRun.MatrixRun.write_result",
    "RustMachine.Native.StackRun.MatrixRun.edges",
    "RustMachine.Native.StackRun.MatrixRun.positions",
    "RustMachine.Native.StackRun.MatrixRun.valid_op",
    "RustMachine.Native.StackRun.MatrixRun.parallel",
    "RustMachine.Native.StackRun.MatrixRun.written",
    "RustMachine.Native.StackRun.MatrixRun.external",
    "RustMachine.Native.StackRun.MatrixRun.packet",
    "RustMachine.Native.StackRun.MatrixRun.calls",
    "RustMachine.Native.StackRun.FixedRun.guard_off",
    "RustMachine.Native.StackRun.FixedRun.sent",
    "RustMachine.Native.StackRun.FixedRun.at_return",
    "RustMachine.Native.StackRun.FixedRun.visit",
    "RustMachine.Native.StackRun.FixedRun.packet_ok",
    "RustMachine.Native.StackRun.FixedRun.observe",
    "RustMachine.Native.StackRun.FixedRun.matched",
    "RustMachine.Native.StackRun.FixedRun.update_view",
    "RustMachine.Native.StackRun.FixedRun.reset_view",
    "RustMachine.Native.StackRun.FixedRun.create", "RustMachine.Native.StackRun.FixedRun.absorb",
    "RustMachine.Native.StackRun.FixedRun.reset",
    "RustMachine.Native.StackRun.FixedRun.store_self",
    "RustMachine.Native.StackRun.FixedRun.raw_call",
    "RustMachine.Native.StackRun.FixedRun.operands", "RustMachine.Native.StackRun.FixedRun.sink",
    "RustMachine.Native.StackRun.FixedRun.send", "RustMachine.Native.StackRun.FixedRun.returned",
    "RustMachine.Native.StackRun.FixedRun.at_result",
    "RustMachine.Native.StackRun.FixedRun.keep_23",
    "RustMachine.Native.StackRun.FixedRun.lower_word",
    "RustMachine.Native.StackRun.FixedRun.passed_word",
    "RustMachine.Native.StackRun.FixedRun.record_tags",
    "RustMachine.Native.StackRun.FixedRun.write_tag",
    "RustMachine.Native.StackRun.FixedRun.unwrap",
    "RustMachine.Native.StackRun.FixedRun.serialized",
    "RustMachine.Native.StackRun.FixedRun.as_slice",
    "RustMachine.Native.StackRun.FixedRun.reset_run",
    "RustMachine.Native.StackRun.FixedRun.initial", "RustMachine.Native.StackRun.FixedRun.done",
    "RustMachine.Native.StackRun.FixedRun.same_receiver",
    "RustMachine.Native.StackRun.FixedRun.edges",
    "RustMachine.Native.StackRun.FixedRun.verified",
    "RustMachine.Native.StackRun.FixedRun.unwatched",
    "RustMachine.Native.StackRun.FixedRun.tagged",
    "RustMachine.Native.StackRun.FixedRun.separate",
    "RustMachine.Native.StackRun.fixed_output",
    "RustMachine.Native.StackRun.Tables.single_tuple",
    "RustMachine.Native.StackRun.Tables.group_tuple",
    "RustMachine.Native.StackRun.Tables.serializer_iff",
    "RustMachine.Native.StackRun.Tables.fixed_transfer",
    "RustMachine.Native.StackRun.Tables.fixed_returned",
    "RustMachine.Native.StackRun.Tables.standard_fields",
    "RustMachine.Native.StackRun.Tables.fixed_standard",
    "RustMachine.Native.StackRun.Tables.fixed_matrix",
    "RustMachine.Native.StackRun.Tables.matrix_fields",
    "RustMachine.Native.StackRun.Tables.standard_tuple",
    "RustMachine.Native.StackRun.Tables.matrix_tuple",
    "RustMachine.Native.StackRun.Tables.matrix_used",
    "RustMachine.Native.StackRun.Tables.ordinary_result",
    "RustMachine.Native.StackRun.Tables.matrix_result",
    "RustMachine.Native.StackRun.Tables.ForwardData.globals",
    "RustMachine.Native.StackRun.Tables.ForwardData.layout",
    "RustMachine.Native.StackRun.Tables.ordinary_child",
    "RustMachine.Native.StackRun.Tables.raised_child",
    "RustMachine.Native.StackRun.Tables.read_block",
    "RustMachine.Native.StackRun.Tables.base_tuple",
    "RustMachine.Native.StackRun.Tables.extension_tuple",
    "RustMachine.Native.StackRun.Tables.projected_bytes",
    "RustMachine.Native.StackRun.Tables.column_tuple",
    "RustMachine.Native.StackRun.Tables.flat_tuple",
    "RustMachine.Native.StackRun.Tables.tuple_image",
    "RustMachine.Native.StackRun.Tables.visible_value",
    "RustMachine.Native.StackRun.Tables.visible_tag",
    "RustMachine.Native.StackRun.Tables.visible_context",
    "RustMachine.Native.StackRun.Tables.visible_slice",
    "RustMachine.Native.StackRun.Tables.word_read",
    "RustMachine.Native.StackRun.Tables.round_read",
    "RustMachine.Native.StackRun.Tables.fixed_owned",
    "RustMachine.Native.StackRun.Tables.fixed_schedule",
    "RustMachine.Native.StackRun.Tables.lift_tuple",
    "RustMachine.Native.StackRun.Tables.round_inj",
    "RustMachine.Native.StackRun.Tables.byte_inj",
    "RustMachine.Native.StackRun.Tables.decoded_context",
    "RustMachine.Native.StackRun.Tables.decoded_round",
    "RustMachine.Native.StackRun.Tables.lifted_fields",
    "RustMachine.Native.StackRun.Tables.parts_eq",
    "RustMachine.Native.StackRun.Tables.prefix_used", "RustMachine.Native.StackRun.Tables.used",
    "RustMachine.Native.StackRun.forward_rules",
    "RustMachine.Native.StackRun.ForwardRun.top",
    "RustMachine.Native.StackRun.ForwardRun.written_digest",
    "RustMachine.Native.StackRun.ForwardRun.recover",
    "RustMachine.Native.StackRun.ForwardRun.destination",
    "RustMachine.Native.StackRun.ForwardRun.calls",
    "RustMachine.Native.StackRun.ForwardRun.single_tuple",
    "RustMachine.Native.StackRun.ForwardRun.group_tuple",
    "RustMachine.Native.StackRun.ForwardRun.every_call",
    "RustMachine.Native.StackRun.ForwardRun.singleton",
    "RustMachine.Native.StackRun.ForwardRun.borrow",
    "RustMachine.Native.StackRun.ForwardRun.single_source",
    "RustMachine.Native.StackRun.ForwardRun.group_source",
    "RustMachine.Native.StackRun.ForwardRun.schedule_tuple",
    "RustMachine.Native.StackRun.ForwardRun.context_borrow",
    "RustMachine.Native.StackRun.ForwardRun.context_ref",
    "RustMachine.Native.StackRun.ForwardRun.as_slice",
    "RustMachine.Native.StackRun.ForwardRun.plain_source",
    "RustMachine.Native.StackRun.ForwardRun.raised_source",
    "RustMachine.Native.StackRun.ForwardRun.plain_tuple",
    "RustMachine.Native.StackRun.ForwardRun.raised_tuple",
    "RustMachine.Native.StackRun.ForwardRun.extension_row",
    "RustMachine.Native.StackRun.ForwardRun.extension",
    "RustMachine.Native.StackRun.ForwardRun.grouped",
    "RustMachine.Native.StackRun.ForwardRun.lifted",
    "RustMachine.Native.StackRun.ForwardRun.base_tuple",
    "RustMachine.Native.StackRun.ForwardRun.lift_args",
    "RustMachine.Native.StackRun.ForwardRun.base_block_args",
    "RustMachine.Native.StackRun.ForwardRun.fixed",
    "RustMachine.Native.StackRun.ForwardRun.forwarded",
    "RustMachine.Native.StackRun.ForwardRun.lift_source",
    "RustMachine.Native.StackRun.ForwardRun.base_source",
    "RustMachine.Native.StackRun.ForwardRun.external",
    "RustMachine.Native.StackRun.ForwardRun.packet",
    "RustMachine.Native.StackRun.ForwardRun.markers",
    "RustMachine.Native.StackRun.ForwardRun.located",
    "RustMachine.Native.StackRun.ForwardRun.visit_return",
    "RustMachine.Native.StackRun.ForwardRun.context_marker",
    "RustMachine.Native.StackRun.ForwardRun.parallel",
    "RustMachine.Native.StackRun.ForwardRun.initial",
    "RustMachine.Native.StackRun.ForwardRun.done",
    "RustMachine.Native.StackRun.ForwardRun.same_receiver",
    "RustMachine.Native.StackRun.ForwardRun.edges",
    "RustMachine.Native.StackRun.ForwardRun.mode_test",
    "RustMachine.Native.StackRun.ForwardRun.width",
    "RustMachine.Native.StackRun.ForwardRun.agrees",
    "RustMachine.Native.StackRun.ForwardRun.finish",
    "RustMachine.Native.StackRun.ForwardRun.verified",
    "RustMachine.Native.StackRun.ForwardRun.written",
    "RustMachine.Native.StackRun.ForwardRun.located_ops",
    "RustMachine.Native.StackRun.ForwardRun.increment",
    "RustMachine.Native.StackRun.ForwardRun.return_sites",
    "RustMachine.Native.StackRun.ForwardRun.return_step",
    "RustMachine.Native.StackRun.ForwardRun.return_edge",
    "RustMachine.Native.StackRun.ForwardRun.forward_zero",
    "RustMachine.Native.StackRun.Tables.LiftInput.words",
    "RustMachine.Native.StackRun.Tables.base_words",
    "RustMachine.Native.StackRun.Tables.serializer_words",
    "RustMachine.Native.StackRun.Tables.BlockRefs.shift",
    "RustMachine.Native.StackRun.Tables.fixed_sextic",
    "RustMachine.Native.StackRun.Tables.BindingRefs.shift",
    "RustMachine.Native.StackRun.Tables.ForwardInput.layout",
    "RustMachine.Native.StackRun.leaf_rules",
    "RustMachine.Native.StackRun.LeafRun.Selected.decoded",
    "RustMachine.Native.StackRun.LeafRun.Selected.calls",
    "RustMachine.Native.StackRun.LeafRun.visit_return",
    "RustMachine.Native.StackRun.LeafRun.parallel",
    "RustMachine.Native.StackRun.LeafRun.external", "RustMachine.Native.StackRun.LeafRun.packet",
    "RustMachine.Native.StackRun.LeafRun.progress",
    "RustMachine.Native.StackRun.LeafRun.same_receiver",
    "RustMachine.Native.StackRun.LeafRun.start",
    "RustMachine.Native.StackRun.LeafRun.Selected.done",
    "RustMachine.Native.StackRun.LeafRun.Selected.edges",
    "RustMachine.Native.StackRun.LeafRun.count_tag",
    "RustMachine.Native.StackRun.LeafRun.joined_tag",
    "RustMachine.Native.StackRun.LeafRun.Aligned.at_row",
    "RustMachine.Native.StackRun.LeafRun.Aligned.hash_args",
    "RustMachine.Native.StackRun.LeafRun.Aligned.returns",
    "RustMachine.Native.StackRun.LeafRun.Aligned.read",
    "RustMachine.Native.StackRun.LeafRun.copy", "RustMachine.Native.StackRun.LeafRun.share",
    "RustMachine.Native.StackRun.LeafRun.get_len",
    "RustMachine.Native.StackRun.LeafRun.hash_registers",
    "RustMachine.Native.StackRun.LeafRun.hash_source",
    "RustMachine.Native.StackRun.LeafRun.prior",
    "RustMachine.Native.StackRun.LeafRun.loop_test",
    "RustMachine.Native.StackRun.LeafRun.bounds_test",
    "RustMachine.Native.StackRun.LeafRun.Aligned.compare",
    "RustMachine.Native.StackRun.LeafRun.Aligned.test",
    "RustMachine.Native.StackRun.LeafRun.Aligned.bound",
    "RustMachine.Native.StackRun.LeafRun.Aligned.required",
    "RustMachine.Native.StackRun.LeafRun.scalar_eq",
    "RustMachine.Native.StackRun.LeafRun.advance_counter",
    "RustMachine.Native.StackRun.LeafRun.setup_ready",
    "RustMachine.Native.StackRun.LeafRun.step_ready",
    "RustMachine.Native.StackRun.LeafRun.aligned_cursor",
    "RustMachine.Native.StackRun.LeafRun.Aligned.cursor",
    "RustMachine.Native.StackRun.LeafRun.Aligned.more",
    "RustMachine.Native.StackRun.LeafRun.Aligned.step",
    "RustMachine.Native.StackRun.LeafRun.remaining",
    "RustMachine.Native.StackRun.LeafRun.back_edge",
    "RustMachine.Native.StackRun.LeafRun.Aligned.move",
    "RustMachine.Native.StackRun.LeafRun.Aligned.finish",
    "RustMachine.Native.StackRun.LeafRun.procedure",
    "RustMachine.Native.StackRun.LeafRun.lower_word", "RustMachine.Native.StackRun.LeafRun.feed",
    "RustMachine.Native.StackRun.LeafRun.read_word",
    "RustMachine.Native.StackRun.LeafRun.length_test",
    "RustMachine.Native.StackRun.LeafRun.length_bound",
    "RustMachine.Native.StackRun.LeafRun.located_ops",
    "RustMachine.Native.StackRun.LeafRun.increment",
    "RustMachine.Native.StackRun.LeafRun.cursor_append",
    "RustMachine.Native.StackRun.LeafRun.written_step",
    "RustMachine.Native.StackRun.LeafRun.slots_checked",
    "RustMachine.Native.StackRun.LeafRun.positions",
    "RustMachine.Native.StackRun.LeafRun.positions_iff",
    "RustMachine.Native.StackRun.LeafRun.written",
    "RustMachine.Native.StackRun.LeafRun.Selected.resolve",
    "RustMachine.Native.StackRun.LeafRun.Selected.size",
    "RustMachine.Native.StackRun.LeafRun.Returns.tail",
    "RustMachine.Native.StackRun.LeafRun.Returns.done",
    "RustMachine.Native.StackRun.LeafRun.recover",
    "RustMachine.Native.StackRun.Tables.BlockInput.words",
    "RustMachine.Native.StackRun.Tables.LeafStored.at_row",
    "RustMachine.Native.StackRun.Tables.LeafStored.block_input",
    "RustMachine.Native.StackRun.Tables.SliceAt.identify",
    "RustMachine.Native.StackRun.Tables.LeafStored.counted",
    "RustMachine.Native.StackRun.Tables.LeafStored.joined",
    "RustMachine.Native.StackRun.Tables.LeafStored.ready",
    "RustMachine.Native.StackRun.Tables.operations",
    "RustMachine.Native.StackRun.Tables.LeafInput.view",
    "RustMachine.Native.StackRun.Tables.LeafStored.valid",
    "RustMachine.Native.StackRun.Tables.leaves_code",
    "RustMachine.Native.StackRun.Tables.replay_one",
    "RustMachine.Native.StackRun.Tables.replay_hashes",
    "RustMachine.Native.StackRun.Tables.replay_loop",
    "RustMachine.Native.StackRun.Tables.joined_clear",
    "RustMachine.Native.StackRun.Tables.leaf_at", "RustMachine.Native.StackRun.Tables.at_key",
    "RustMachine.Native.StackRun.Tables.exact_leaf",
    "RustMachine.Native.StackRun.Tables.Stored.checked_queries",
    "RustMachine.Native.StackRun.Tables.CheckedQueries.unique",
    "RustMachine.Native.StackRun.Tables.merkle_valid",
    "RustMachine.Native.StackRun.Tables.merkle_args",
    "RustMachine.Native.StackRun.Tables.merkle_checked",
    "RustMachine.Native.StackRun.slice_reply",
    "RustMachine.Native.StackRun.worker_rules",
    "RustMachine.Native.StackRun.GroupRun.SelectedGroup.calls",
    "RustMachine.Native.StackRun.GroupRun.packet",
    "RustMachine.Native.StackRun.GroupRun.SelectedGroup.leaf_decoded",
    "RustMachine.Native.StackRun.GroupRun.SelectedGroup.path_decoded",
    "RustMachine.Native.StackRun.GroupRun.visit_return",
    "RustMachine.Native.StackRun.GroupRun.parallel",
    "RustMachine.Native.StackRun.GroupRun.external",
    "RustMachine.Native.StackRun.GroupRun.progress",
    "RustMachine.Native.StackRun.GroupRun.same_receiver",
    "RustMachine.Native.StackRun.GroupRun.SelectedGroup.done",
    "RustMachine.Native.StackRun.GroupRun.SelectedGroup.edges",
    "RustMachine.Native.StackRun.GroupRun.SelectedGroup.parts",
    "RustMachine.Native.StackRun.GroupRun.SelectedGroup.result",
    "RustMachine.Native.StackRun.GroupRun.SelectedGroup.leaf_args",
    "RustMachine.Native.StackRun.GroupRun.SelectedGroup.path_args",
    "RustMachine.Native.StackRun.GroupRun.test_groups",
    "RustMachine.Native.StackRun.GroupRun.test_paths",
    "RustMachine.Native.StackRun.GroupRun.less_than",
    "RustMachine.Native.StackRun.GroupRun.SelectedGroup.checks",
    "RustMachine.Native.StackRun.GroupRun.SelectedGroup.required",
    "RustMachine.Native.StackRun.GroupRun.procedure",
    "RustMachine.Native.StackRun.GroupRun.lower_word",
    "RustMachine.Native.StackRun.GroupRun.feed",
    "RustMachine.Native.StackRun.GroupRun.read_word",
    "RustMachine.Native.StackRun.GroupRun.reg11", "RustMachine.Native.StackRun.GroupRun.reg41",
    "RustMachine.Native.StackRun.GroupRun.written_step",
    "RustMachine.Native.StackRun.GroupRun.located_ops",
    "RustMachine.Native.StackRun.GroupRun.increment",
    "RustMachine.Native.StackRun.GroupRun.move", "RustMachine.Native.StackRun.GroupRun.finish",
    "RustMachine.Native.StackRun.GroupRun.initial",
    "RustMachine.Native.StackRun.GroupRun.priorLeaves",
    "RustMachine.Native.StackRun.GroupRun.priorPath",
    "RustMachine.Native.StackRun.GroupRun.returned",
    "RustMachine.Native.StackRun.GroupRun.bounds_checked",
    "RustMachine.Native.StackRun.GroupRun.positions",
    "RustMachine.Native.StackRun.GroupRun.positions_iff",
    "RustMachine.Native.StackRun.GroupRun.written",
    "RustMachine.Native.StackRun.GroupRun.inputs",
    "RustMachine.Native.StackRun.GroupRun.exact_group",
    "RustMachine.Native.StackRun.GroupRun.unit", "RustMachine.Native.StackRun.GroupRun.recover",
    "RustMachine.Native.StackRun.Tables.as_slice",
    "RustMachine.Native.StackRun.Tables.Chosen.leaf",
    "RustMachine.Native.StackRun.Tables.Chosen.path",
    "RustMachine.Native.StackRun.Tables.Params.count",
    "RustMachine.Native.StackRun.Tables.Batch.length",
    "RustMachine.Native.StackRun.Tables.size_bound",
    "RustMachine.Native.StackRun.Tables.LeafInput.words",
    "RustMachine.Native.StackRun.Tables.PathInput.words",
    "RustMachine.Native.StackRun.Tables.at_index", "RustMachine.Native.StackRun.Tables.element",
    "RustMachine.Native.StackRun.Tables.Stored.choose",
    "RustMachine.Native.StackRun.Tables.Stored.elements",
    "RustMachine.Native.StackRun.Tables.Stored.selection",
    "RustMachine.Native.StackRun.Tables.group_inj",
    "RustMachine.Native.StackRun.Tables.path_inj",
    "RustMachine.Native.StackRun.Tables.fixed_word",
    "RustMachine.Native.StackRun.Tables.fixed_field",
    "RustMachine.Native.StackRun.Tables.fixed_digest",
    "RustMachine.Native.StackRun.Tables.Fixed.vec",
    "RustMachine.Native.StackRun.Tables.Fixed.array",
    "RustMachine.Native.StackRun.Tables.fixed_group",
    "RustMachine.Native.StackRun.Tables.fixed_path",
    "RustMachine.Native.StackRun.Tables.shifted",
    "RustMachine.Native.StackRun.Tables.shifted_slice",
    "RustMachine.Native.StackRun.Tables.Stored.shift",
    "RustMachine.Native.StackRun.Tables.Stored.bounds",
    "RustMachine.Native.StackRun.Tables.Stored.parent",
    "RustMachine.Native.StackRun.Inside.sized_leaves",
    "RustMachine.Native.StackRun.Inside.leaves",
    "RustMachine.Native.StackRun.Interpretation.leaves",
    "RustMachine.Native.StackRun.replay_leaves",
    "RustMachine.Native.StackRun.replay_roots",
    "RustMachine.Native.StackRun.Inside.digest",
    "RustMachine.Native.StackRun.Interpretation.digest",
    "RustMachine.Native.StackRun.Interpretation.matrix",
    "RustMachine.Native.StackRun.Interpretation.stacked",
    "RustMachine.Native.StackRun.Interpretation.slots",
    "RustMachine.Native.StackRun.Interpretation.collector",
    "RustMachine.Native.StackRun.Interpretation.manifest",
    "RustMachine.Native.StackRun.Interpretation.uniform",
    "RustMachine.Native.StackRun.Interpretation.geometry",
    "RustMachine.Native.StackRun.Interpretation.used",
    "RustMachine.Native.StackRun.Interpretation.public_key",
    "RustMachine.Native.StackRun.Interpretation.plain_root",
    "RustMachine.Native.StackRun.replay_digest",
    "RustMachine.Native.StackRun.replay_matrix",
    "RustMachine.Native.StackRun.replay_stacked",
    "RustMachine.Native.StackRun.replay_slots",
    "RustMachine.Native.StackRun.slotRoots_injective",
    "RustMachine.Native.StackRun.replay_plain_root",
    "RustMachine.Native.StackRun.table_reply",
    "RustMachine.Native.StackRun.Tables.result_cases", "RustMachine.Native.StackRun.Tables.good",
    "RustMachine.Native.StackRun.Tables.counted", "RustMachine.Native.StackRun.Tables.assembled",
    "RustMachine.Native.StackRun.Tables.no_changes",
    "RustMachine.Native.StackRun.Tables.at_length", "RustMachine.Native.StackRun.Tables.checked",
    "RustMachine.Native.StackRun.Tables.joined",
    "RustMachine.Native.StackRun.Tables.word_inj", "RustMachine.Native.StackRun.Tables.flag_inj",
    "RustMachine.Native.StackRun.Tables.field_inj", "RustMachine.Native.StackRun.Tables.vec_inj",
    "RustMachine.Native.StackRun.Tables.array_inj",
    "RustMachine.Native.StackRun.Tables.decode_iff",
    "RustMachine.Native.StackRun.Tables.slice_iff",
    "RustMachine.Native.StackRun.Tables.sliced_iff", "RustMachine.Native.StackRun.Tables.length",
    "RustMachine.Native.StackRun.Tables.success_iff",
    "RustMachine.Native.StackRun.Tables.error_iff",
    "RustMachine.Native.StackRun.hash_reply", "RustMachine.Native.StackRun.shake_reset",
    "RustMachine.Native.StackRun.Inside.merkle",
    "RustMachine.Native.StackRun.Interpretation.merkle",
    "RustMachine.Native.StackRun.Interpretation.path",
    "RustMachine.Native.StackRun.Interpretation.opening",
    "RustMachine.Native.StackRun.Interpretation.roots",
    "RustMachine.Native.StackRun.vector_reply",
    "RustMachine.Native.StackRun.dispatch_rules", "RustMachine.Native.StackRun.Laws.for_call",
    "RustMachine.Native.StackRun.dispatch_private",
    "RustMachine.Native.StackRun.PrivateLaws.for_call",
    "RustMachine.Native.StackRun.dispatch_parallel",
    "RustMachine.Native.StackRun.dispatch_external",
    "RustMachine.Native.StackRun.CallbackEntry.call",
    "RustMachine.Native.StackRun.CallbackEntry.operands",
    "RustMachine.Native.StackRun.group_decoded",
    "RustMachine.Native.StackRun.dispatch_advance", "RustMachine.Native.StackRun.dispatch_edges",
    "RustMachine.Native.StackRun.dispatch_initial", "RustMachine.Native.StackRun.dispatch_end",
    "RustMachine.Native.StackRun.dispatch_state",
    "RustMachine.Native.StackRun.dispatch_slots", "RustMachine.Native.StackRun.dispatch_written",
    "RustMachine.Native.StackRun.marker_call", "RustMachine.Native.StackRun.group_operands",
    "RustMachine.Native.StackRun.marker_input", "RustMachine.Native.StackRun.group_marshal",
    "RustMachine.Native.StackRun.unit_result",
    "RustMachine.Native.Direct.return_marker",
    "RustMachine.Native.StackRun.worker_data",
    "RustMachine.Native.StackRun.parallel_marshal",
    "RustMachine.Native.StackRun.ticket_arguments", "RustMachine.Native.StackRun.schedule_only",
    "RustMachine.Native.StackRun.absent_order",
    "RustMachine.Native.StackRun.begin_bank", "RustMachine.Native.StackRun.advance_bank",
    "RustMachine.Native.StackRun.next_bank",
    "RustMachine.Native.StackRun.layouts", "RustMachine.Native.StackRun.worker_site",
    "RustMachine.Native.StackRun.callback_values", "RustMachine.Native.StackRun.free_values",
    "RustMachine.Native.StackRun.parallel_values", "RustMachine.Native.StackRun.origin_bank",
    "RustMachine.Native.StackRun.current_bank",
    "RustMachine.Native.StackRun.outside_batch", "RustMachine.Native.StackRun.outside_trailer",
    "RustMachine.Native.StackRun.Independent.enumerate",
    "RustMachine.Native.StackRun.order_indices",
    "RustMachine.Native.StackRun.origin", "RustMachine.Native.StackRun.public_size",
    "RustMachine.Native.StackRun.next_size", "RustMachine.Native.StackRun.plain_spot",
    "RustMachine.Native.StackRun.exact_range", "RustMachine.Native.StackRun.exact_size",
    "RustMachine.Native.StackRun.realized",
    "RustMachine.Native.StackRun.ticket_entry", "RustMachine.Native.StackRun.ReadJobs.run",
    "RustMachine.Native.StackRun.ReadJobs.complete",
    "RustMachine.Native.StackRun.worker_sites", "RustMachine.Native.StackRun.worker_target",
    "RustMachine.Native.StackRun.worker_apply", "RustMachine.Native.StackRun.worker_comparison",
    "RustMachine.Native.StackRun.worker_input",
    "RustMachine.Native.StackRun.same_jobs", "RustMachine.Native.StackRun.whir_jobs",
    "RustMachine.Native.StackRun.table_jobs", "RustMachine.Native.StackRun.lifted_jobs",
    "RustMachine.Native.StackRun.started", "RustMachine.Native.StackRun.batch_status",
    "RustMachine.Native.StackRun.batch_arguments", "RustMachine.Native.StackRun.child_run",
    "RustMachine.Native.StackRun.begin_record", "RustMachine.Native.StackRun.forget",
    "RustMachine.Native.StackRun.advance_record", "RustMachine.Native.StackRun.reported",
    "RustMachine.Native.StackRun.completed",
    "RustMachine.Native.StackRun.Inside.report",
    "RustMachine.Native.StackRun.Inside.opening_reply",
    "RustMachine.Native.StackRun.Inside.roster_reply",
    "RustMachine.Native.StackRun.Inside.key_reply",
    "RustMachine.Native.StackRun.future", "RustMachine.Native.StackRun.raw_poll",
    "RustMachine.Native.StackRun.raw_unwrap", "RustMachine.Native.StackRun.Inside.accepted",
    "RustMachine.Native.StackRun.Inside.verified", "RustMachine.Native.StackRun.poll_accept",
    "RustMachine.Native.StackRun.unwrap_verdict",
    "RustMachine.Native.StackRun.contained", "RustMachine.Native.StackRun.concrete",
    "RustMachine.Native.StackRun.pq128", "RustMachine.Native.StackRun.any_return",
    "RustMachine.Native.StackRun.Accepted.unique", "RustMachine.Native.StackRun.Accepted.calls",
    "RustMachine.Native.StackRun.Laws.recover", "RustMachine.Native.StackRun.Laws.public",
    "RustMachine.Native.StackRun.Accepted.project",
    "RustMachine.Native.StackRun.LocalRules.ordinary",
    "RustMachine.Native.StackRun.Laws.descend",
    "RustMachine.Native.StackRun.PrivateLaws.descend",
    "RustMachine.Native.StackRun.PrivateRules.combine",
    "RustMachine.Native.StackRun.comparison", "RustMachine.Native.StackRun.input_slot",
    "RustMachine.Native.StackRun.visit_unchecked", "RustMachine.Native.StackRun.polling",
    "RustMachine.Native.StackRun.voted_ok",
    "RustMachine.Native.StackRun.initial", "RustMachine.Native.StackRun.Inside.child",
    "RustMachine.Native.StackRun.Inside.apply",
    "RustMachine.Native.StackRun.free_info", "RustMachine.Native.StackRun.selected_info",
    "RustMachine.Native.StackRun.Inside.start",
    "RustMachine.Native.StackRun.visit_info", "RustMachine.Native.StackRun.parallel_info",
    "RustMachine.Native.StackRun.procedure_info", "RustMachine.Native.StackRun.source_info",
    "RustMachine.Native.StackRun.phase_info", "RustMachine.Native.StackRun.packet_info",
    "RustMachine.Native.StackRun.supplied_info", "RustMachine.Native.StackRun.filled_info",
    "RustMachine.Native.StackRun.operands_info", "RustMachine.Native.StackRun.stamped",
    "RustMachine.Native.StackRun.frame_iff",
    "RustMachine.Native.StackRun.public_start", "RustMachine.Native.StackRun.private_start",
    "RustMachine.Native.StackRun.Inside.keeps_constants",
    "RustMachine.Native.StackRun.RosterRun.which",
    "RustMachine.Native.StackRun.RosterRun.result_eq",
    "RustMachine.Native.StackRun.RosterRun.exact_value",
    "RustMachine.Native.StackRun.RosterRun.read_back",
    "RustMachine.Native.StackRun.RosterRun.rebuild_all",
    "RustMachine.Native.StackRun.RosterRun.replay",
    "RustMachine.Native.StackRun.ManifestRun.injective",
    "RustMachine.Native.StackRun.ManifestRun.replay",
    "RustMachine.Native.StackRun.UniformRun.which",
    "RustMachine.Native.StackRun.UniformRun.active",
    "RustMachine.Native.StackRun.UniformRun.selected",
    "RustMachine.Native.StackRun.UniformRun.replay",
    "RustMachine.Native.StackRun.GeometryRun.replay",
    "RustMachine.Native.StackRun.UsedRun.which",
    "RustMachine.Native.StackRun.UsedRun.replay",
    "RustMachine.Native.StackRun.KeyRun.which",
    "RustMachine.Native.StackRun.KeyRun.active",
    "RustMachine.Native.StackRun.KeyRun.selected",
    "RustMachine.Native.StackRun.KeyRun.success",
    "RustMachine.Native.StackRun.KeyRun.replay",
    "RustMachine.Native.StackRun.inside", "RustMachine.Native.StackRun.invoked",
    "RustMachine.Native.SourceRun.contained", "RustMachine.Native.SourceRun.concrete",
    "RustMachine.Native.SourceRun.pq128", "RustMachine.Native.SourceRun.any_return",
    "RustMachine.Native.SourceRun.Accepted.linked",
    "RustMachine.Native.SourceRun.Accepted.unique",
    "RustMachine.Native.SourceRun.Accepted.calls",
    "RustMachine.Native.SourceRun.Implements.recover",
    "RustMachine.Native.SourceRun.Accepted.link",
    "RustMachine.Native.SourceRun.Private.nested_calls",
    "RustMachine.Native.SourceRun.Includes.apply",
    "RustMachine.Native.SourceRun.Includes.callbacks",
    "RustMachine.Native.SourceRun.Includes.jobs", "RustMachine.Native.SourceRun.BodyRules.lift",
    "RustMachine.Native.SourceRun.Boundaries.lift", "RustMachine.Native.SourceRun.Rules.lift",
    "RustMachine.Native.SourceRun.Rules.block", "RustMachine.Native.SourceRun.Rules.verifier",
    "RustMachine.Native.SourceRun.Rules.child",
    "RustMachine.Native.SourceRun.Boundaries.finish",
    "RustMachine.Native.SourceRun.Trailer.unique", "RustMachine.Native.SourceRun.trailer_read",
    "RustMachine.Native.SourceRun.Trailer.selected",
    "RustMachine.Native.SourceRun.Trailer.query", "RustMachine.Native.SourceRun.quiet_query",
    "RustMachine.Native.SourceRun.quiet_event",
    "RustMachine.Native.SourceRun.BodyRules.fold",
    "RustMachine.Native.SourceRun.BodyRules.segment",
    "RustMachine.Native.SourceRun.BodyRules.advance",
    "RustMachine.Native.SourceRun.CanReturn.advance",
    "RustMachine.Native.SourceRun.StepData.Valid.exit",
    "RustMachine.Native.SourceRun.Spot.event",
    "RustMachine.Native.SourceRun.offered_word", "RustMachine.Native.SourceRun.offered_unwrap",
    "RustMachine.Native.SourceRun.offered_action", "RustMachine.Native.SourceRun.exit_operands",
    "RustMachine.Native.SourceRun.access_at", "RustMachine.Native.SourceRun.access_last",
    "RustMachine.Native.SourceRun.unchanged", "RustMachine.Native.SourceRun.put_need",
    "RustMachine.Native.SourceRun.need", "RustMachine.Native.SourceRun.exit_need",
    "RustMachine.Native.SourceRun.control",
    "RustMachine.Native.SourceRun.recovered", "RustMachine.Native.SourceRun.nested_call",
    "RustMachine.Native.SourceRun.verifier_return",
    "RustMachine.Native.SourceRun.Transition.replay", "RustMachine.Native.SourceRun.continued",
    "RustMachine.Native.SourceRun.simulate",
    "RustMachine.Native.SourceRun.invoke_iff", "RustMachine.Native.SourceRun.accepted_iff",
    "RustMachine.Native.SourceRun.Accepted.inputs",
    "RustMachine.Native.StaticRun.returns", "RustMachine.Native.StaticRun.execution",
    "RustMachine.Native.StaticRun.fixed_layout", "RustMachine.Native.StaticRun.initial",
    "RustMachine.Native.StaticRun.caller", "RustMachine.Native.StaticRun.verifier",
    "RustMachine.Native.StaticRun.trace", "RustMachine.Native.StaticRun.frame",
    "RustMachine.Native.StaticRun.execute",
    "RustMachine.Native.KeyMemory.failure_eq", "RustMachine.Native.KeyMemory.concrete",
    "RustMachine.Native.KeyMemory.pq128", "RustMachine.Native.KeyMemory.any_return",
    "RustMachine.Native.KeyMemory.public_start", "RustMachine.Native.KeyMemory.Arguments.unique",
    "RustMachine.Native.KeyMemory.arguments", "RustMachine.Native.KeyMemory.initialized",
    "RustMachine.Native.KeyMemory.execution",
    "RustMachine.Native.KeyMemory.prepared_inj", "RustMachine.Native.KeyMemory.packed_setup",
    "RustMachine.Native.KeyMemory.packed_bundle", "RustMachine.Native.KeyMemory.packed_key",
    "RustMachine.Native.KeyMemory.CallerAt.unique", "RustMachine.Native.KeyMemory.caller",
    "RustMachine.Native.KeyMemory.KeysAt.unique", "RustMachine.Native.KeyMemory.verifier_keys",
    "RustMachine.Native.KeyMemory.stored_string", "RustMachine.Native.KeyMemory.stored_basis",
    "RustMachine.Native.KeyMemory.fold_inj", "RustMachine.Native.KeyMemory.stored_fold",
    "RustMachine.Native.KeyMemory.stored_matrix", "RustMachine.Native.KeyMemory.matrix_inj",
    "RustMachine.Native.KeyMemory.stored_bundle", "RustMachine.Native.KeyMemory.bundle_inj",
    "RustMachine.Native.KeyMemory.sizes_inj", "RustMachine.Native.KeyMemory.stored_sizes",
    "RustMachine.Native.KeyMemory.scalar_inj", "RustMachine.Native.KeyMemory.stored_schedule",
    "RustMachine.Native.KeyMemory.schedule_inj", "RustMachine.Native.KeyMemory.stored_lift",
    "RustMachine.Native.KeyMemory.lift_inj", "RustMachine.Native.KeyMemory.stored_inner",
    "RustMachine.Native.KeyMemory.inner_inj",
    "RustMachine.Native.KeyMemory.array_eq", "RustMachine.Native.KeyMemory.role_inj",
    "RustMachine.Native.KeyMemory.specification_inj",
    "RustMachine.Native.KeyMemory.descriptor_inj",
    "RustMachine.Native.KeyMemory.role_fields_inj", "RustMachine.Native.KeyMemory.backend_inj",
    "RustMachine.Native.KeyMemory.map4_inj",
    "RustMachine.Native.KeyMemory.descriptor_fields_inj",
    "RustMachine.Native.KeyMemory.stored_descriptor",
    "RustMachine.Native.KeyMemory.number_inj", "RustMachine.Native.KeyMemory.flag_inj",
    "RustMachine.Native.KeyMemory.owned_inj", "RustMachine.Native.KeyMemory.literal_text",
    "RustMachine.Native.KeyMemory.literal_inj", "RustMachine.Native.KeyMemory.str_inj",
    "RustMachine.Native.KeyMemory.optionalSize_inj", "RustMachine.Native.KeyMemory.family_inj",
    "RustMachine.Native.KeyMemory.nat_eq", "RustMachine.Native.KeyMemory.vec_eq",
    "RustMachine.Native.KeyMemory.bytes_eq", "RustMachine.Native.KeyMemory.config_inj",
    "RustMachine.Native.KeyMemory.rotation_inj", "RustMachine.Native.KeyMemory.switching_inj",
    "RustMachine.Native.KeyMemory.key_inj", "RustMachine.Native.KeyMemory.stored_key",
    "RustMachine.Native.KeyMemory.bytes_inj", "RustMachine.Native.KeyMemory.stored_parameters",
    "RustMachine.Native.KeyMemory.parameters_inj", "RustMachine.Native.KeyMemory.stored_roots",
    "RustMachine.Native.KeyMemory.commitment_inj", "RustMachine.Native.KeyMemory.optional_inj",
    "RustMachine.Native.StatementMemory.failure_eq",
    "RustMachine.Native.StatementMemory.concrete", "RustMachine.Native.StatementMemory.pq128",
    "RustMachine.Native.StatementMemory.any_return",
    "RustMachine.Native.StatementMemory.InputsAt.unique",
    "RustMachine.Native.StatementMemory.inputs",
    "RustMachine.Native.StatementMemory.initialized",
    "RustMachine.Native.StatementMemory.execution",
    "RustMachine.Native.StatementMemory.wired_fields",
    "RustMachine.Native.StatementMemory.injective", "RustMachine.Native.StatementMemory.read",
    "RustMachine.Native.StatementMemory.traverse", "RustMachine.Native.StatementMemory.fetched",
    "RustMachine.Native.StatementMemory.read_rows",
    "RustMachine.Native.StatementMemory.statement_slot",
    "RustMachine.Native.StatementMemory.contents_inj",
    "RustMachine.Native.StatementMemory.dereference",
    "RustMachine.Native.StatementMemory.read_row",
    "RustMachine.Native.StatementMemory.separate", "RustMachine.Native.StatementMemory.lookup",
    "RustMachine.Native.StatementMemory.by_index", "RustMachine.Native.StatementMemory.outside",
    "RustMachine.Native.StatementMemory.wire_inj", "RustMachine.Native.StatementMemory.gate_inj",
    "RustMachine.Native.StatementMemory.index_inj",
    "RustMachine.Native.StatementMemory.program_inj",
    "RustMachine.Native.StatementMemory.reference", "RustMachine.Native.StatementMemory.placed",
    "RustMachine.Native.ProofMemory.any_return",
    "RustMachine.Native.ProofMemory.execution", "RustMachine.Native.ProofMemory.failure_eq",
    "RustMachine.Native.ProofMemory.concrete", "RustMachine.Native.ProofMemory.pq128",
    "RustMachine.Native.ProofMemory.data_slot", "RustMachine.Native.ProofMemory.present",
    "RustMachine.Native.ProofMemory.unique", "RustMachine.Native.ProofMemory.initialized",
    "RustMachine.Native.ProofMemory.root_shape",
    "RustMachine.Native.ProofMemory.coefficients_inj",
    "RustMachine.Native.ProofMemory.ciphertext_inj", "RustMachine.Native.ProofMemory.stored",
    "RustMachine.Native.ProofMemory.faithful",
    "RustMachine.Native.ProofMemory.gold_inj", "RustMachine.Native.ProofMemory.sextic_inj",
    "RustMachine.Native.ProofMemory.digest_inj",
    "RustMachine.Native.LinkedRun.any_return",
    "RustMachine.Native.LinkedRun.Accepted.unique",
    "RustMachine.Native.LinkedRun.Accepted.calls", "RustMachine.Native.LinkedRun.contained",
    "RustMachine.Native.LinkedRun.concrete", "RustMachine.Native.LinkedRun.pq128",
    "RustMachine.Native.LinkedRun.Accepted.public", "RustMachine.Native.LinkedRun.accepted_iff",
    "RustMachine.Native.LinkedRun.Accepted.tight",
    "RustMachine.Native.LinkedRun.Accepted.replay",
    "RustMachine.Native.LinkedRun.dispatch_iff", "RustMachine.Native.LinkedRun.returned_iff",
    "RustMachine.Native.LinkedRun.project", "RustMachine.Native.LinkedRun.simulated",
    "RustMachine.Native.LinkedRun.initial", "RustMachine.Native.LinkedRun.initialized",
    "RustMachine.Native.LinkedRun.read_result", "RustMachine.Native.LinkedRun.Returned.call",
    "RustMachine.Native.PublicRun.library_iff", "RustMachine.Native.PublicRun.inner",
    "RustMachine.Native.PublicRun.all_methods", "RustMachine.Native.PublicRun.returned_iff",
    "RustMachine.Native.PublicRun.accepted_iff", "RustMachine.Native.PublicRun.Accepted.actual",
    "RustMachine.Native.PublicRun.change_layout", "RustMachine.Native.PublicRun.Inside.blocks",
    "RustMachine.Native.PublicRun.change_tree", "RustMachine.Native.PublicRun.change_call",
    "RustMachine.Native.PublicRun.Inside.branch", "RustMachine.Native.PublicRun.Inside.leave",
    "RustMachine.Native.PublicRun.Inside.exit", "RustMachine.Native.PublicRun.Inside.moves",
    "RustMachine.Native.PublicRun.Inside.invoke", "RustMachine.Native.PublicRun.Inside.apply",
    "RustMachine.Native.PublicRun.Inside.callbacks", "RustMachine.Native.PublicRun.Inside.jobs",
    "RustMachine.Native.PublicRun.Inside.action",
    "RustMachine.Native.PublicRun.contained", "RustMachine.Native.PublicRun.concrete",
    "RustMachine.Native.PublicRun.pq128", "RustMachine.Native.PublicRun.any_return",
    "RustMachine.Native.PublicRun.verifier_type",
    "RustMachine.Native.PublicRun.Accepted.verifier",
    "RustMachine.Native.PublicRun.Accepted.unique",
    "RustMachine.Native.PublicRun.Accepted.calls",
    "RustMachine.Native.PublicRun.enter", "RustMachine.Native.PublicRun.simulated",
    "RustMachine.Native.PublicRun.Accepted.project",
    "RustMachine.Native.PublicRun.Accepted.execution",
    "RustMachine.Native.PublicRun.Accepted.layout",
    "RustMachine.Native.PublicRun.checked_path", "RustMachine.Native.PublicRun.many_frame",
    "RustMachine.Native.PublicRun.prepared_frame",
    "RustMachine.Native.PublicRun.passes_of_range", "RustMachine.Native.PublicRun.gate_call",
    "RustMachine.Native.PublicRun.gate_step", "RustMachine.Native.PublicRun.true_branch",
    "RustMachine.Native.PublicRun.tail_return",
    "RustMachine.Native.PublicRun.direct_path", "RustMachine.Native.PublicRun.demo_frame",
    "RustMachine.Native.PublicRun.direct_frame",
    "RustMachine.Native.PublicRun.link", "RustMachine.Native.PublicRun.call_edge",
    "RustMachine.Native.PublicRun.last_block", "RustMachine.Native.PublicRun.unit",
    "RustMachine.Native.PublicRun.finish",
    "RustMachine.Native.PublicRun.no_extra", "RustMachine.Native.PublicRun.passed",
    "RustMachine.Native.PublicRun.ordinary",
    "RustMachine.Native.PublicRun.demo_eq", "RustMachine.Native.PublicRun.four_eq",
    "RustMachine.Native.PublicRun.demo_inputs", "RustMachine.Native.PublicRun.direct_inputs",
    "RustMachine.Native.PublicRun.gate_inputs", "RustMachine.Native.PublicRun.four_inputs",
    "RustMachine.Native.PublicRun.ask", "RustMachine.Native.PublicRun.store",
    "RustMachine.Native.PublicRun.advance", "RustMachine.Native.PublicRun.prefix_ops",
    "RustMachine.Native.PublicRun.assigned", "RustMachine.Native.PublicRun.call_op",
    "RustMachine.Native.PublicRun.lift_tree", "RustMachine.Native.PublicRun.embedded",
    "RustMachine.Native.PublicRun.downstream_iff", "RustMachine.Native.PublicRun.invoke_iff",
    "RustMachine.Native.PublicRun.internal", "RustMachine.Native.PublicRun.moves",
    "RustMachine.Native.PublicRun.lift_exit", "RustMachine.Native.PublicRun.blocks",
    "RustMachine.Native.PublicRun.gate_window_iff", "RustMachine.Native.PublicRun.gate_ffi",
    "RustMachine.Native.PublicRun.functions", "RustMachine.Native.PublicRun.operations",
    "RustMachine.Native.PublicRun.payload", "RustMachine.Native.PublicRun.arithmetic",
    "RustMachine.Native.PublicRun.gate_count", "RustMachine.Native.PublicRun.in_range",
    "RustMachine.Native.PublicRun.result", "RustMachine.Native.PublicRun.child_abi",
    "RustMachine.Native.PublicRun.routed",
    "RustMachine.Native.RawRun.failure_eq", "RustMachine.Native.RawRun.concrete",
    "RustMachine.Native.RawRun.pq128", "RustMachine.Native.RawRun.any_return",
    "RustMachine.Native.RawRun.accepted_iff", "RustMachine.Native.RawRun.Accepted.heap",
    "RustMachine.Native.RawRun.Accepted.unique", "RustMachine.Native.RawRun.Accepted.calls",
    "RustMachine.Native.RawRun.entry", "RustMachine.Native.RawRun.records",
    "RustMachine.Native.RawRun.frame_eq", "RustMachine.Native.RawRun.tree_eq",
    "RustMachine.Native.RawRun.call_eq",
    "RustMachine.Native.RawRun.to_blocks", "RustMachine.Native.RawRun.of_blocks",
    "RustMachine.Native.RawRun.end_query", "RustMachine.Native.RawRun.finish_iff",
    "RustMachine.Native.RawRun.conditional", "RustMachine.Native.RawRun.choice",
    "RustMachine.Native.RawRun.exit_eq",
    "RustMachine.Native.RawRun.next_op", "RustMachine.Native.RawRun.at_time",
    "RustMachine.Native.RawRun.finished", "RustMachine.Native.RawRun.inspected",
    "RustMachine.Native.RawRun.body",
    "RustMachine.Native.RawRun.same_input", "RustMachine.Native.RawRun.observed",
    "RustMachine.Native.RawRun.earlier", "RustMachine.Native.RawRun.check_iff",
    "RustMachine.Native.RawRun.erase", "RustMachine.Native.RawRun.split",
    "RustMachine.Native.HeapRun.concrete", "RustMachine.Native.HeapRun.pq128",
    "RustMachine.Native.HeapRun.any_return",
    "RustMachine.Native.HeapRun.call", "RustMachine.Native.HeapRun.entry",
    "RustMachine.Native.HeapRun.unique", "RustMachine.Native.HeapRun.records",
    "RustMachine.Native.HeapRun.returns", "RustMachine.Native.HeapRun.terminal",
    "RustMachine.Native.HeapRun.normal", "RustMachine.Native.HeapRun.entry_type",
    "RustMachine.Native.HeapRun.frame",
    "RustMachine.Native.HeapRun.supplied", "RustMachine.Native.HeapRun.scalar_input",
    "RustMachine.Native.HeapRun.local_need", "RustMachine.Native.HeapRun.register",
    "RustMachine.Native.HeapRun.agreement",
    "RustMachine.Native.HeapRun.demand", "RustMachine.Native.HeapRun.site_word",
    "RustMachine.Native.HeapRun.reads", "RustMachine.Native.HeapRun.same_replies",
    "RustMachine.Native.HeapRun.write",
    "RustMachine.Native.HeapRun.body_prefix", "RustMachine.Native.HeapRun.exit_prefix",
    "RustMachine.Native.HeapRun.block", "RustMachine.Native.HeapRun.replay",
    "RustMachine.Native.HeapRun.commands_eq", "RustMachine.Native.HeapRun.position",
    "RustMachine.Native.HeapRun.fold", "RustMachine.Native.HeapRun.body",
    "RustMachine.Native.HeapRun.query_at", "RustMachine.Native.HeapRun.updated",
    "RustMachine.Native.HeapRun.exited",
    "RustMachine.Native.Fallible.Accepted.stateful",
    "RustMachine.Native.Fallible.Accepted.unique", "RustMachine.Native.Fallible.Accepted.calls",
    "RustMachine.Native.Fallible.contained", "RustMachine.Native.Fallible.concrete",
    "RustMachine.Native.Fallible.pq128", "RustMachine.Native.Fallible.any_return",
    "RustMachine.Native.Fallible.frame_forward", "RustMachine.Native.Fallible.tree_forward",
    "RustMachine.Native.Fallible.call_forward", "RustMachine.Native.Fallible.Accepted.project",
    "RustMachine.Native.Fallible.Blocks.forward", "RustMachine.Native.Fallible.enter",
    "RustMachine.Native.Fallible.returned",
    "RustMachine.Native.Fallible.run_forward", "RustMachine.Native.Fallible.exit_forward",
    "RustMachine.Native.Fallible.provided", "RustMachine.Native.Fallible.operands",
    "RustMachine.Native.Fallible.advance", "RustMachine.Native.Fallible.carry",
    "RustMachine.Native.Stateful.failure_eq", "RustMachine.Native.Stateful.realized_failure",
    "RustMachine.Native.Stateful.concrete", "RustMachine.Native.Stateful.pq128",
    "RustMachine.Native.Stateful.any_return",
    "RustMachine.Native.Stateful.Accepted.ullbc", "RustMachine.Native.Stateful.Accepted.unique",
    "RustMachine.Native.Stateful.Accepted.calls", "RustMachine.Native.Stateful.replay_constant",
    "RustMachine.Native.Stateful.constant_iff", "RustMachine.Native.Stateful.realized",
    "RustMachine.Native.Stateful.metered",
    "RustMachine.Native.Stateful.frame_eq", "RustMachine.Native.Stateful.tree_eq",
    "RustMachine.Native.Stateful.call_eq", "RustMachine.Native.Stateful.accepted_iff",
    "RustMachine.Native.Stateful.Blocks.forward", "RustMachine.Native.Stateful.back",
    "RustMachine.Native.Stateful.blocks_iff",
    "RustMachine.Native.Stateful.exit_iff", "RustMachine.Native.Stateful.continued",
    "RustMachine.Native.Stateful.commands_eq", "RustMachine.Native.Stateful.instruction_eq",
    "RustMachine.Native.Stateful.body_forward", "RustMachine.Native.Stateful.body_back",
    "RustMachine.Native.Stateful.run_forward", "RustMachine.Native.Stateful.run_back",
    "RustMachine.Native.Stateful.provide", "RustMachine.Native.Stateful.Reaches.inputs",
    "RustMachine.Native.Stateful.Reaches.operands", "RustMachine.Native.Stateful.start_eq",
    "RustMachine.Native.Stateful.result_eq", "RustMachine.Native.Stateful.action_iff",
    "RustMachine.Native.Stateful.starts", "RustMachine.Native.Stateful.Reaches.unique",
    "RustMachine.Native.Stateful.Reaches.step", "RustMachine.Native.Stateful.Reaches.go",
    "RustMachine.Native.Stateful.Reaches.restored_eq",
    "RustMachine.Native.Stateful.Route.snoc", "RustMachine.Native.Stateful.Route.progress",
    "RustMachine.Native.Stateful.Route.idle", "RustMachine.Native.Stateful.Route.stationary",
    "RustMachine.Native.Stateful.Route.reconstruct",
    "RustMachine.Native.Stateful.Step.same", "RustMachine.Native.Stateful.descends",
    "RustMachine.Native.Stateful.Step.decrease",
    "RustMachine.Native.Ullbc.failure_eq", "RustMachine.Native.Ullbc.realized_failure",
    "RustMachine.Native.Ullbc.concrete", "RustMachine.Native.Ullbc.pq128",
    "RustMachine.Native.Ullbc.any_return",
    "RustMachine.Native.Ullbc.Accepted.unique", "RustMachine.Native.Ullbc.Accepted.calls",
    "RustMachine.Native.Ullbc.provide_constant", "RustMachine.Native.Ullbc.decoded",
    "RustMachine.Native.Ullbc.ofLive_eq", "RustMachine.Native.Ullbc.represents",
    "RustMachine.Native.Ullbc.complete", "RustMachine.Native.Ullbc.metered",
    "RustMachine.Native.Ullbc.frame_eq", "RustMachine.Native.Ullbc.tree_eq",
    "RustMachine.Native.Ullbc.call_eq", "RustMachine.Native.Ullbc.accepted_iff",
    "RustMachine.Native.Ullbc.Accepted.checked",
    "RustMachine.Native.Ullbc.Blocks.project", "RustMachine.Native.Ullbc.recover",
    "RustMachine.Native.Ullbc.blocks_iff",
    "RustMachine.Native.Ullbc.edge_eq", "RustMachine.Native.Ullbc.leave_iff",
    "RustMachine.Native.Ullbc.finish_eq", "RustMachine.Native.Ullbc.execute_eq",
    "RustMachine.Native.Ullbc.body_eq",
    "RustMachine.Native.Ullbc.ordinary_eq", "RustMachine.Native.Ullbc.invoke_eq",
    "RustMachine.Native.Ullbc.write_eq", "RustMachine.Native.Ullbc.local_eq",
    "RustMachine.Native.Ullbc.evaluate_same", "RustMachine.Native.Ullbc.Program.direct_eq",
    "RustMachine.Native.Ullbc.Program.source_eq",
    "RustMachine.Native.Ullbc.numbered", "RustMachine.Native.Ullbc.located",
    "RustMachine.Native.Ullbc.equation", "RustMachine.Native.Ullbc.demand_site",
    "RustMachine.Native.Ullbc.word", "RustMachine.Native.Ullbc.same_need",
    "RustMachine.Native.LiveCode.available", "RustMachine.Native.LiveCode.inventory",
    "RustMachine.Native.LiveCode.unique_positions", "RustMachine.Native.LiveCode.counts",
    "RustMachine.Native.LiveCode.outside", "RustMachine.Native.LiveCode.kept",
    "RustMachine.Native.LiveCode.status_request", "RustMachine.Native.LiveCode.status_live",
    "RustMachine.Native.LiveCode.row_iff", "RustMachine.Native.LiveCode.live_word_iff",
    "RustMachine.Native.LiveCode.driver_iff", "RustMachine.Native.LiveCode.located",
    "RustMachine.Native.LiveCode.computed", "RustMachine.Native.LiveCode.reduces",
    "RustMachine.Native.LiveCode.supply", "RustMachine.Native.LiveCode.request",
    "RustMachine.Native.LiveCode.failure_eq", "RustMachine.Native.LiveCode.recover_failure",
    "RustMachine.Native.LiveCode.concrete", "RustMachine.Native.LiveCode.pq128",
    "RustMachine.Native.LiveCode.any_return",
    "RustMachine.Native.LiveCode.represents", "RustMachine.Native.LiveCode.own",
    "RustMachine.Native.LiveCode.Represents.acceptance",
    "RustMachine.Native.LiveCode.Represents.measure",
    "RustMachine.Native.LiveCode.Represents.project",
    "RustMachine.Native.LiveCode.Equivalent.accepted",
    "RustMachine.Native.LiveCode.Equivalent.metered", "RustMachine.Native.LiveCode.accepted_iff",
    "RustMachine.Native.LiveCode.metered",
    "RustMachine.Native.LiveCode.Equivalent.blocks", "RustMachine.Native.LiveCode.finish",
    "RustMachine.Native.LiveCode.Equivalent.tree",
    "RustMachine.Native.LiveCode.Equivalent.record",
    "RustMachine.Native.LiveCode.Equivalent.recorded",
    "RustMachine.Native.LiveCode.test", "RustMachine.Native.LiveCode.branch",
    "RustMachine.Native.LiveCode.trailer_test", "RustMachine.Native.LiveCode.check",
    "RustMachine.Native.LiveCode.Equivalent.leave",
    "RustMachine.Native.LiveCode.action", "RustMachine.Native.LiveCode.compared",
    "RustMachine.Native.LiveCode.Equivalent.step",
    "RustMachine.Native.LiveCode.Equivalent.instructions",
    "RustMachine.Native.LiveCode.formula", "RustMachine.Native.LiveCode.compute",
    "RustMachine.Native.LiveCode.installed", "RustMachine.Native.LiveCode.Equivalent.operands",
    "RustMachine.Native.LiveCode.Equivalent.exit",
    "RustMachine.Native.LiveCode.retained", "RustMachine.Native.LiveCode.restore",
    "RustMachine.Native.LiveCode.roundtrip", "RustMachine.Native.LiveCode.Equivalent.symm",
    "RustMachine.Native.LiveCode.projected",
    "RustMachine.Native.CheckedTrace.unit_result",
    "RustMachine.Native.CheckedTrace.Accepts.native",
    "RustMachine.Native.CheckedTrace.accepted_iff",
    "RustMachine.Native.CheckedTrace.Accepts.measured",
    "RustMachine.Native.CheckedTrace.underlying",
    "RustMachine.Native.CheckedTrace.frame_corresponds", "RustMachine.Native.CheckedTrace.trees",
    "RustMachine.Native.CheckedTrace.calls",
    "RustMachine.Native.CheckedTrace.Blocks.path", "RustMachine.Native.CheckedTrace.record",
    "RustMachine.Native.CheckedTrace.Blocks.checked",
    "RustMachine.Native.LocalReplay.failure_eq",
    "RustMachine.Native.LocalReplay.recover_failure", "RustMachine.Native.LocalReplay.pq128",
    "RustMachine.Native.LocalReplay.any_return",
    "RustMachine.Native.LocalReplay.recorded", "RustMachine.Native.LocalReplay.preserves",
    "RustMachine.Native.LocalReplay.recorded_iff", "RustMachine.Native.LocalReplay.measured_at",
    "RustMachine.Native.LocalReplay.metered",
    "RustMachine.Native.LocalReplay.recorded_action",
    "RustMachine.Native.LocalReplay.recorded_exit",
    "RustMachine.Native.LocalReplay.Matches.instructions",
    "RustMachine.Native.LocalReplay.Matches.path",
    "RustMachine.Native.LocalReplay.forward", "RustMachine.Native.LocalReplay.trees",
    "RustMachine.Native.LocalReplay.calls", "RustMachine.Native.LocalReplay.equivalent",
    "RustMachine.Native.LocalReplay.accepted_iff",
    "RustMachine.Native.LocalReplay.position", "RustMachine.Native.LocalReplay.Matches.steps",
    "RustMachine.Native.LocalReplay.Matches.leave", "RustMachine.Native.LocalReplay.blocks",
    "RustMachine.Native.LocalReplay.replace_action",
    "RustMachine.Native.LocalReplay.replace_exit", "RustMachine.Native.LocalReplay.found.number",
    "RustMachine.Native.LocalReplay.Matches.back",
    "RustMachine.Native.LocalReplay.Matches.reach",
    "RustMachine.Native.LocalReplay.Matches.symm",
    "RustMachine.Native.LocalReplay.recovered", "RustMachine.Native.LocalReplay.installed",
    "RustMachine.Native.LocalReplay.operands",
    "RustMachine.Native.LocalReplay.matches_recovered",
    "RustMachine.Native.LocalReplay.starts", "RustMachine.Native.LocalReplay.Reaches.unique",
    "RustMachine.Native.LocalReplay.Reaches.step", "RustMachine.Native.LocalReplay.Reaches.go",
    "RustMachine.Native.LocalReplay.Reaches.restore_eq",
    "RustMachine.Native.LocalReplay.Route.snoc", "RustMachine.Native.LocalReplay.Route.progress",
    "RustMachine.Native.LocalReplay.Route.idle",
    "RustMachine.Native.LocalReplay.Route.stationary",
    "RustMachine.Native.LocalReplay.Route.reconstruct",
    "RustMachine.Native.LocalReplay.found.unique", "RustMachine.Native.LocalReplay.Hop.stable",
    "RustMachine.Native.LocalReplay.Hop.progress", "RustMachine.Native.LocalReplay.Hop.same",
    "RustMachine.Native.LocalReplay.exit_progress", "RustMachine.Native.LocalReplay.branch",
    "RustMachine.Native.LocalReplay.exit",
    "RustMachine.Native.LocalReplay.single", "RustMachine.Native.LocalReplay.many",
    "RustMachine.Native.LocalReplay.advance", "RustMachine.Native.LocalReplay.action",
    "RustMachine.Native.LocalReplay.apply_site", "RustMachine.Native.LocalReplay.callbacks",
    "RustMachine.Native.LocalReplay.batch_effect",
    "RustMachine.Native.LocalReplay.hash", "RustMachine.Native.LocalReplay.primitive",
    "RustMachine.Native.LocalReplay.effects",
    "RustMachine.Native.Checked.contained", "RustMachine.Native.Checked.concrete",
    "RustMachine.Native.Checked.pq128", "RustMachine.Native.Checked.any_return",
    "RustMachine.Native.Checked.annotated_iff", "RustMachine.Native.Checked.Returns.project",
    "RustMachine.Native.Checked.Returns.unique", "RustMachine.Native.Checked.Returns.ordinary",
    "RustMachine.Native.Checked.Returns.calls",
    "RustMachine.Native.Checked.same_depth", "RustMachine.Native.Checked.same_tree",
    "RustMachine.Native.Checked.same_call", "RustMachine.Native.Checked.release_tree",
    "RustMachine.Native.Checked.release",
    "RustMachine.Native.Checked.facts_iff", "RustMachine.Native.Checked.inspect_iff",
    "RustMachine.Native.Checked.active", "RustMachine.Native.Checked.Blocks.recheck",
    "RustMachine.Native.Checked.Blocks.release",
    "RustMachine.Native.Checked.calculation", "RustMachine.Native.Checked.allocated",
    "RustMachine.Native.Checked.initial", "RustMachine.Native.Checked.advance",
    "RustMachine.Native.Checked.Includes.invoke", "RustMachine.Native.Checked.Includes.apply",
    "RustMachine.Native.Checked.Includes.callbacks", "RustMachine.Native.Checked.Includes.jobs",
    "RustMachine.Native.Checked.Includes.action", "RustMachine.Native.Checked.Includes.steps",
    "RustMachine.Native.Checked.Includes.body", "RustMachine.Native.Checked.Includes.branch",
    "RustMachine.Native.Checked.Includes.leave",
    "RustMachine.Native.Checked.away", "RustMachine.Native.Checked.preserve",
    "RustMachine.Native.Checked.preserve_until", "RustMachine.Native.Checked.index",
    "RustMachine.Native.Checked.computation", "RustMachine.Native.Checked.at_access",
    "RustMachine.Native.Checked.take_statements", "RustMachine.Native.Checked.cut",
    "RustMachine.Native.Checked.atomic_origin", "RustMachine.Native.Checked.origins",
    "RustMachine.Native.Checked.after_origin", "RustMachine.Native.Checked.position",
    "RustMachine.Native.Checked.last_write", "RustMachine.Native.Checked.final_state",
    "RustMachine.Native.Checked.value_of_test", "RustMachine.Native.Checked.passed_iff",
    "RustMachine.Native.Checked.outgoing", "RustMachine.Native.Checked.next_edge",
    "RustMachine.Native.Checked.target",
    "RustMachine.Native.Checked.storage", "RustMachine.Native.Checked.internal",
    "RustMachine.Native.Checked.from_snapshot", "RustMachine.Native.Checked.compute_word",
    "RustMachine.Native.Checked.Code.evaluated", "RustMachine.Native.Checked.result",
    "RustMachine.Native.Checked.unchanged", "RustMachine.Native.Checked.raw_result",
    "RustMachine.Native.Checked.no_guard", "RustMachine.Native.Checked.plain_word",
    "RustMachine.Native.Checked.unused", "RustMachine.Native.Checked.unguarded",
    "RustMachine.Native.Checked.expression_word", "RustMachine.Native.Checked.expression_passes",
    "RustMachine.Native.Release.failure_eq", "RustMachine.Native.Release.concrete",
    "RustMachine.Native.Release.pq128", "RustMachine.Native.Release.any_return",
    "RustMachine.Native.Release.accepted_iff", "RustMachine.Native.Release.Accepted.ordinary",
    "RustMachine.Native.Release.machine_iff", "RustMachine.Native.Release.project",
    "RustMachine.Native.Release.Accepted.calls", "RustMachine.Native.Release.Accepted.unique",
    "RustMachine.Native.Release.frame_ordinary", "RustMachine.Native.Release.frame_corresponds",
    "RustMachine.Native.Release.tree_corresponds", "RustMachine.Native.Release.call_corresponds",
    "RustMachine.Native.Release.same_tree", "RustMachine.Native.Release.call_iff",
    "RustMachine.Native.Release.same_block", "RustMachine.Native.Release.Blocks.ordinary",
    "RustMachine.Native.Release.normal_blocks",
    "RustMachine.Native.Release.decode_encode", "RustMachine.Native.Release.encode_decode",
    "RustMachine.Native.Release.ordinary_branch", "RustMachine.Native.Release.normal_branch",
    "RustMachine.Native.Release.leave_eq",
    "RustMachine.Native.Release.drop_calls",
    "RustMachine.Native.Release.operation_put", "RustMachine.Native.Release.operation_unwrap",
    "RustMachine.Native.Release.operation_visit", "RustMachine.Native.Release.operation_invoke",
    "RustMachine.Native.Release.statement_eq", "RustMachine.Native.Release.callee_eq",
    "RustMachine.Native.Release.ending_eq", "RustMachine.Native.Release.statements_eq",
    "RustMachine.Native.Release.ordinary_sequence", "RustMachine.Native.Release.normal_sequence",
    "RustMachine.Native.Release.returns_iff", "RustMachine.Native.Release.put_iff",
    "RustMachine.Native.Release.unwrap_iff", "RustMachine.Native.Release.visit_iff",
    "RustMachine.Native.Release.poll_iff", "RustMachine.Native.Release.success",
    "RustMachine.Native.Release.chain_stay",
    "RustMachine.Native.Release.Atomic.ordinary", "RustMachine.Native.Release.atomic",
    "RustMachine.Native.Direct.helpers", "RustMachine.Native.Direct.classified",
    "RustMachine.Native.Direct.ordinary_calls", "RustMachine.Native.Direct.Code.Returns.calls",
    "RustMachine.Native.Direct.local_body", "RustMachine.Native.Direct.classify_call",
    "RustMachine.Native.Direct.Dispatch.primitive_step",
    "RustMachine.Native.Direct.dispatch_iff",
    "RustMachine.Native.Direct.active_iff", "RustMachine.Native.Direct.inactive",
    "RustMachine.Native.Direct.local_dispatch", "RustMachine.Native.Direct.local_route",
    "RustMachine.Native.Direct.helper_silent", "RustMachine.Native.Direct.helper_unchanged",
    "RustMachine.Native.Direct.helper_never_method",
    "RustMachine.Native.Direct.library_iff", "RustMachine.Native.Direct.library_step",
    "RustMachine.Native.Direct.imports",
    "RustMachine.Native.Direct.checked_import", "RustMachine.Native.Direct.quiet_import",
    "RustMachine.Native.Direct.distinct_import", "RustMachine.Native.Direct.local_operations",
    "RustMachine.Native.Direct.local_results", "RustMachine.Native.Direct.arithmetic",
    "RustMachine.Native.Direct.primitive",
    "RustMachine.Native.Direct.normalize_word", "RustMachine.Native.Direct.base_test",
    "RustMachine.Native.Direct.pair_test", "RustMachine.Native.Direct.list_test",
    "RustMachine.Native.Direct.same_components", "RustMachine.Native.Direct.extension_test",
    "RustMachine.Native.Direct.extension_iff",
    "RustMachine.Native.Direct.no_alternative", "RustMachine.Native.Direct.no_slice",
    "RustMachine.Native.Direct.boundaries", "RustMachine.Native.Direct.library_call",
    "RustMachine.Native.Direct.ordinary_imports",
    "RustMachine.Native.Direct.quiet_result", "RustMachine.Native.Direct.distinct",
    "RustMachine.Native.Direct.call_site", "RustMachine.Native.Direct.linked",
    "RustMachine.Native.Direct.ordinary_linkage",
    "RustMachine.Native.Direct.Code.Returns.linkage",
    "RustMachine.Native.Direct.union_eq", "RustMachine.Native.Direct.any_concrete",
    "RustMachine.Native.Direct.any_pq128", "RustMachine.Native.Direct.any_return",
    "RustMachine.Native.Direct.projection", "RustMachine.Native.Direct.project",
    "RustMachine.Native.Direct.returns_iff", "RustMachine.Native.Direct.determined",
    "RustMachine.Native.Direct.Code.Returns.records",
    "RustMachine.Native.Direct.Code.Returns.driver",
    "RustMachine.Native.Direct.read_emit", "RustMachine.Native.Direct.recovered",
    "RustMachine.Native.Direct.recover_all", "RustMachine.Native.Direct.implements_code",
    "RustMachine.Native.Direct.same_execution", "RustMachine.Native.Direct.ordinary_iff",
    "RustMachine.Native.Direct.table_schedule", "RustMachine.Native.Direct.Agrees.refl",
    "RustMachine.Native.Direct.Agrees.symm", "RustMachine.Native.Direct.Agrees.trans",
    "RustMachine.Native.Direct.installed", "RustMachine.Native.Direct.tree",
    "RustMachine.Native.Direct.record", "RustMachine.Native.Direct.record_iff",
    "RustMachine.Native.Direct.word_iff", "RustMachine.Native.Direct.args_iff",
    "RustMachine.Native.Direct.table_iff", "RustMachine.Native.Direct.parallel_word",
    "RustMachine.Native.Direct.word", "RustMachine.Native.Direct.args",
    "RustMachine.Native.Direct.table",
    "RustMachine.Native.Direct.jobs", "RustMachine.Native.Direct.action",
    "RustMachine.Native.Direct.instructions", "RustMachine.Native.Direct.branch",
    "RustMachine.Native.Direct.path",
    "RustMachine.Native.Direct.instruction_need", "RustMachine.Native.Direct.exit_need",
    "RustMachine.Native.Direct.table_site", "RustMachine.Native.Direct.table_site_iff",
    "RustMachine.Native.Direct.assign_tag",
    "RustMachine.Native.Direct.unit_callbacks", "RustMachine.Native.Direct.returned_unit",
    "RustMachine.Native.Direct.dispatch", "RustMachine.Native.Direct.actual_replies",
    "RustMachine.Native.Indexed.union_eq", "RustMachine.Native.Indexed.any_concrete",
    "RustMachine.Native.Indexed.any_pq128", "RustMachine.Native.Indexed.any_return",
    "RustMachine.Native.Indexed.actual_tickets", "RustMachine.Native.Indexed.enumerated",
    "RustMachine.Native.Indexed.Code.Returns.records",
    "RustMachine.Native.Indexed.Code.Returns.driver",
    "RustMachine.Native.Indexed.recover_all", "RustMachine.Native.Indexed.implements_code",
    "RustMachine.Native.Indexed.same_execution", "RustMachine.Native.Indexed.ordinary_iff",
    "RustMachine.Native.Indexed.projection", "RustMachine.Native.Indexed.project",
    "RustMachine.Native.Indexed.returns_iff", "RustMachine.Native.Indexed.determined",
    "RustMachine.Native.Indexed.allowed", "RustMachine.Native.Indexed.legal",
    "RustMachine.Native.Indexed.installed", "RustMachine.Native.Indexed.same_result",
    "RustMachine.Native.Indexed.tree", "RustMachine.Native.Indexed.record",
    "RustMachine.Native.Indexed.record_iff",
    "RustMachine.Native.Indexed.table_data", "RustMachine.Native.Indexed.normalized_table",
    "RustMachine.Native.Indexed.parallel", "RustMachine.Native.Indexed.using_procedures",
    "RustMachine.Native.Indexed.recovered", "RustMachine.Native.Indexed.retained",
    "RustMachine.Native.Indexed.idempotent",
    "RustMachine.Native.Indexed.split_calls", "RustMachine.Native.Indexed.jobs",
    "RustMachine.Native.Indexed.action", "RustMachine.Native.Indexed.instructions",
    "RustMachine.Native.Indexed.path",
    "RustMachine.Native.Erased.union_eq", "RustMachine.Native.Erased.any_concrete",
    "RustMachine.Native.Erased.any_pq128", "RustMachine.Native.Erased.any_return",
    "RustMachine.Native.Erased.control_iff", "RustMachine.Native.Erased.projection",
    "RustMachine.Native.Erased.project", "RustMachine.Native.Erased.Returns.unique",
    "RustMachine.Native.Erased.determined", "RustMachine.Native.Erased.Returns.records",
    "RustMachine.Native.Erased.Returns.driver",
    "RustMachine.Native.Erased.control_erased", "RustMachine.Native.Control.initial_independent",
    "RustMachine.Native.Control.installed_tags", "RustMachine.Native.Control.partial_tags",
    "RustMachine.Native.Control.trees_iff", "RustMachine.Native.Control.record_tags",
    "RustMachine.Native.Control.Accepted.retag", "RustMachine.Native.Control.tags_iff",
    "RustMachine.Native.Control.retag_meter", "RustMachine.Native.Source.Accepts.same_data",
    "RustMachine.Native.Ordinary.erased_iff",
    "RustMachine.Native.TagState.last_patch", "RustMachine.Native.TagState.snapshot_patch",
    "RustMachine.Native.TagState.of_snapshot", "RustMachine.Native.Erased.record_operands",
    "RustMachine.Native.TagState.matches_of_erased",
    "RustMachine.Native.TagState.installed", "RustMachine.Native.TagState.finish",
    "RustMachine.Native.TagState.tree", "RustMachine.Native.TagState.accepts",
    "RustMachine.Native.TagState.continuation", "RustMachine.Native.TagState.retag",
    "RustMachine.Native.TagState.branch", "RustMachine.Native.TagState.trailer_test",
    "RustMachine.Native.TagState.leave", "RustMachine.Native.TagState.path",
    "RustMachine.Native.TagState.restored", "RustMachine.Native.TagState.produced",
    "RustMachine.Native.TagState.action", "RustMachine.Native.TagState.tested",
    "RustMachine.Native.TagState.instruction", "RustMachine.Native.TagState.sequence",
    "RustMachine.Native.Control.project", "RustMachine.Native.Control.union_eq",
    "RustMachine.Native.Control.any_concrete", "RustMachine.Native.Control.any_pq128",
    "RustMachine.Native.Control.any_return",
    "RustMachine.Native.Control.record_fixed", "RustMachine.Native.Control.Accepted.standard",
    "RustMachine.Native.Control.Accepted.measure",
    "RustMachine.Native.Control.Accepted.determined", "RustMachine.Native.Control.returns_iff",
    "RustMachine.Native.Control.returns_projection",
    "RustMachine.Native.Control.Returns.records", "RustMachine.Native.Control.Returns.driver",
    "RustMachine.Native.Weights.available", "RustMachine.Native.Weights.same_root",
    "RustMachine.Native.Weights.same_transform", "RustMachine.Native.Weights.same_ntt",
    "RustMachine.Native.Weights.standard_serves", "RustMachine.Native.Weights.installed",
    "RustMachine.Native.Weights.standard_execution",
    "RustMachine.Native.Weights.same_cache", "RustMachine.Native.Weights.transfer",
    "RustMachine.Native.Weights.ReadyAt.transferTo",
    "RustMachine.Native.Weights.SameCache.preserve",
    "RustMachine.Native.Weights.other_procedure", "RustMachine.Native.Weights.operands",
    "RustMachine.Native.Weights.frame", "RustMachine.Native.Weights.preserve",
    "RustMachine.Native.Weights.replace_service", "RustMachine.Native.Weights.services_iff",
    "RustMachine.Native.Weights.pushed_length", "RustMachine.Native.Weights.point_length",
    "RustMachine.Native.Weights.point_code", "RustMachine.Native.Weights.source_points",
    "RustMachine.Native.Weights.point_call", "RustMachine.Native.Weights.read_point",
    "RustMachine.Native.Weights.linked", "RustMachine.Native.Weights.inherits",
    "RustMachine.Native.Weights.source_inputs", "RustMachine.Native.Weights.accepted_inputs",
    "RustMachine.Native.Weights.entries", "RustMachine.Native.Weights.dispatched",
    "RustMachine.Native.Weights.arguments", "RustMachine.Native.Weights.final_calls",
    "RustMachine.Native.Weights.routes",
    "RustMachine.Native.Weights.rotation_digits", "RustMachine.Native.Weights.switch_digits",
    "RustMachine.Native.Weights.checked", "RustMachine.Native.Weights.schedule",
    "RustMachine.Native.Weights.direct_entry", "RustMachine.Native.Weights.fused_entry",
    "RustMachine.Native.Weights.prefixed_entry", "RustMachine.Native.Weights.key_entry",
    "RustMachine.Native.Weights.batch_entry",
    "RustMachine.Native.Weights.original", "RustMachine.Native.Weights.batch_window",
    "RustMachine.Native.Weights.wrappers", "RustMachine.Native.Weights.parameters",
    "RustMachine.Native.Weights.Safe.allowed", "RustMachine.Native.Weights.Safe.trivial",
    "RustMachine.Native.Weights.Safe.fastPath", "RustMachine.Native.Weights.projection",
    "RustMachine.Native.Weights.initial", "RustMachine.Native.Weights.prepared",
    "RustMachine.Native.Weights.Packed.valid", "RustMachine.Native.Weights.Packed.scan",
    "RustMachine.Native.Weights.Packed.selected", "RustMachine.Native.Weights.independent",
    "RustMachine.Native.Weights.ReadyAt.swap",
    "RustMachine.Native.Control.Accepted.execution",
    "RustMachine.Native.Control.Accepted.replay", "RustMachine.Native.Control.Accepted.driver",
    "RustMachine.Native.Control.Accepted.unique", "RustMachine.Native.Control.Accepted.records",
    "RustMachine.Native.Control.failure_eq", "RustMachine.Native.Control.concrete",
    "RustMachine.Native.Control.pq128", "RustMachine.Native.Control.arbitrary_return",
    "RustMachine.Native.Control.compute", "RustMachine.Native.Control.read_result",
    "RustMachine.Native.Control.operands_eq", "RustMachine.Native.Control.finish",
    "RustMachine.Native.Control.forwards", "RustMachine.Native.Control.backwards",
    "RustMachine.Native.Control.calls_iff", "RustMachine.Native.Control.accepted_iff",
    "RustMachine.Native.Control.projection", "RustMachine.Native.Control.same_values",
    "RustMachine.Native.Control.lower_eq",
    "RustMachine.Native.Segment.inputs_ok", "RustMachine.Native.tree.inputs_ok",
    "RustMachine.Native.verifier_samples", "RustMachine.Native.Source.Accepts.samples",
    "RustMachine.Native.Source.Accepts.beep_disabled",
    "RustMachine.Native.Source.Accepts.replace_results", "RustMachine.Native.Source.results_iff",
    "RustMachine.Native.Ordinary.results_iff", "RustMachine.Native.Ordinary.result_point",
    "RustMachine.Native.samples_wrappers", "RustMachine.Native.samples_parameters",
    "RustMachine.Native.samples_entries", "RustMachine.Native.samples_choices",
    "RustMachine.Native.samples_rounds", "RustMachine.Native.samples_all",
    "RustMachine.Native.local_samples",
    "RustMachine.Native.Kernel.whir_profile", "RustMachine.Native.initial_samples",
    "RustMachine.Native.prepared_samples", "RustMachine.Native.Feed.at_member",
    "RustMachine.Native.Segment.profile_link", "RustMachine.Native.original_samples",
    "RustMachine.Native.childrenMeet.separate", "RustMachine.Native.Enter.preserve",
    "RustMachine.Native.Dispatch.preserve", "RustMachine.Native.Jobs.preserve",
    "RustMachine.Native.Action.preserve", "RustMachine.Native.Instructions.preserve",
    "RustMachine.Native.Branch.preserve", "RustMachine.Native.Path.preserve",
    "RustMachine.Native.Source.tree_results",
    "RustMachine.Native.Ordinary.resolved", "RustMachine.Native.Ordinary.Blocks.resolved",
    "RustMachine.Native.Ordinary.frame_result", "RustMachine.Native.Ordinary.same_operands",
    "RustMachine.Native.Ordinary.same_start", "RustMachine.Native.Ordinary.call_resolved",
    "RustMachine.Native.Ordinary.Primitive.payload",
    "RustMachine.Native.Ordinary.Invoke.payload", "RustMachine.Native.Ordinary.Invoke.profile",
    "RustMachine.Native.Ordinary.Step.mark", "RustMachine.Native.Ordinary.Sequence.mark",
    "RustMachine.Native.Ordinary.Leave.reaches", "RustMachine.Native.Ordinary.Blocks.writes",
    "RustMachine.Native.Ordinary.installed", "RustMachine.Native.Ordinary.gathering",
    "RustMachine.Native.Ordinary.Blocks.covered",
    "RustMachine.Native.Ordinary.call_local", "RustMachine.Native.Ordinary.call_receiver",
    "RustMachine.Native.Ordinary.call_round",
    "RustMachine.Native.verifier_round", "RustMachine.Native.receiver_payload",
    "RustMachine.Native.Machine.visit",
    "RustMachine.Native.Ordinary.submission_unit", "RustMachine.Native.Ordinary.unit_off",
    "RustMachine.Native.Ordinary.unit_procedures", "RustMachine.Native.Ordinary.unit_local",
    "RustMachine.Native.Ordinary.unit_payload", "RustMachine.Native.Ordinary.call_unit",
    "RustMachine.Native.Ordinary.Blocks.result_eq",
    "RustMachine.Native.Ordinary.Apply.written", "RustMachine.Native.Ordinary.Apply.silent",
    "RustMachine.Native.Ordinary.Batch.silent", "RustMachine.Native.Ordinary.Step.clean",
    "RustMachine.Native.Ordinary.Step.agree", "RustMachine.Native.Ordinary.Sequence.agree",
    "RustMachine.Native.Ordinary.Leave.agree", "RustMachine.Native.Ordinary.Blocks.agree",
    "RustMachine.Native.Ordinary.Blocks.consistent",
    "RustMachine.Native.inputs_append", "RustMachine.Native.move_inputs",
    "RustMachine.Native.read_inputs", "RustMachine.Native.silent_inputs",
    "RustMachine.Native.active_inputs", "RustMachine.Native.Foreign.input_count",
    "RustMachine.Native.Counted.send", "RustMachine.Native.Enter.inputs",
    "RustMachine.Native.Segment.inputs", "RustMachine.Native.Frame.inputs",
    "RustMachine.Native.tree.inputs", "RustMachine.Native.Accepted.input_count",
    "RustMachine.Native.Ordinary.Accepted.input_count",
    "RustMachine.Native.Ordinary.longest_iff", "RustMachine.Native.Ordinary.usage_iff",
    "RustMachine.Native.Ordinary.Accepted.executed",
    "RustMachine.Native.Ordinary.Accepted.metered",
    "RustMachine.Native.Ordinary.Accepted.unique", "RustMachine.Native.Ordinary.failure_eq",
    "RustMachine.Native.Ordinary.concrete", "RustMachine.Native.Ordinary.pq128",
    "RustMachine.Native.Ordinary.arbitrary_return",
    "RustMachine.Native.Ordinary.frame_corresponds",
    "RustMachine.Native.Ordinary.tree_corresponds",
    "RustMachine.Native.Ordinary.call_corresponds", "RustMachine.Native.Ordinary.accepted_iff",
    "RustMachine.Native.Ordinary.Accepted.replay", "RustMachine.Native.Ordinary.Accepted.driver",
    "RustMachine.Native.Ordinary.Leave.record", "RustMachine.Native.Ordinary.leave",
    "RustMachine.Native.Ordinary.Blocks.record", "RustMachine.Native.Ordinary.blocks_of_path",
    "RustMachine.Native.Ordinary.compare_iff", "RustMachine.Native.Ordinary.last_call",
    "RustMachine.Native.Ordinary.Effect.record", "RustMachine.Native.Ordinary.effect",
    "RustMachine.Native.Ordinary.Step.record", "RustMachine.Native.Ordinary.step",
    "RustMachine.Native.Ordinary.Sequence.record",
    "RustMachine.Native.Ordinary.sequence_of_instructions",
    "RustMachine.Native.Ordinary.Callbacks.record", "RustMachine.Native.Ordinary.callbacks",
    "RustMachine.Native.Ordinary.Batch.record", "RustMachine.Native.Ordinary.batch_of_jobs",
    "RustMachine.Native.Ordinary.primitive_iff", "RustMachine.Native.Ordinary.Invoke.record",
    "RustMachine.Native.Ordinary.invoke", "RustMachine.Native.Ordinary.Apply.record",
    "RustMachine.Native.Ordinary.apply_call",
    "RustMachine.Native.Ordinary.operations_iff", "RustMachine.Native.Ordinary.local_iff",
    "RustMachine.Native.Ordinary.constructor_active", "RustMachine.Native.Ordinary.emission_iff",
    "RustMachine.Native.Ordinary.arithmetic_iff",
    "RustMachine.Native.Source.Accepts.valid", "RustMachine.Native.Source.Accepts.verify",
    "RustMachine.Native.Source.Accepts.live", "RustMachine.Native.Source.Accepts.reconstructed",
    "RustMachine.Native.source_concrete", "RustMachine.Native.source_pq128",
    "RustMachine.Native.WriteDraw.shared_trace", "RustMachine.Native.Source.checks",
    "RustMachine.Native.Procedures.checks",
    "RustMachine.Native.ReadAt.check_proof", "RustMachine.Native.shared_order",
    "RustMachine.Native.shared_cons", "RustMachine.Native.shared_stop",
    "RustMachine.Native.shared_next",
    "RustMachine.Native.ExecutionFacts.zero_subclaim", "RustMachine.Native.Source.zero",
    "RustMachine.Native.Procedures.zero_parts", "RustMachine.Native.Procedures.zero",
    "RustMachine.Native.ExecutionFacts.zero_rounds",
    "RustMachine.Native.Occurs.reduced_shape", "RustMachine.Native.Visits.reduced_claim",
    "RustMachine.Native.zero_rounds_result", "RustMachine.Native.zero_rounds_run",
    "RustMachine.Native.ExecutionFacts.verify_rounds",
    "RustMachine.Native.four_letters", "RustMachine.Native.six_letters",
    "RustMachine.Native.ReadAt.rounds_initial",
    "RustMachine.Native.roundsProof_inj", "RustMachine.Native.rounds_result",
    "RustMachine.Native.rounds_run",
    "RustMachine.Native.packedValue_inj", "RustMachine.Native.ExecutionFacts.packed_rounds",
    "RustMachine.Native.PackedOrder.trace",
    "RustMachine.Native.PackedOrder.follow", "RustMachine.Native.ReadAt.packed_argument",
    "RustMachine.Native.prime_extra", "RustMachine.Native.packed_extra",
    "RustMachine.Native.packed_suffix",
    "RustMachine.Native.ExecutionFacts.reduction",
    "RustMachine.Native.reductionValue_inj", "RustMachine.Native.firstPair_inj",
    "RustMachine.Native.reduction_result", "RustMachine.Native.reduction_run",
    "RustMachine.Native.ExecutionFacts.zero_start",
    "RustMachine.Native.ExecutionFacts.packed_start",
    "RustMachine.Native.ExecutionFacts.zero_bind",
    "RustMachine.Native.ExecutionFacts.packed_bind",
    "RustMachine.Native.zero_bind_suffix", "RustMachine.Native.packed_bind_suffix",
    "RustMachine.Native.vector_bytes", "RustMachine.Native.packed_line",
    "RustMachine.Native.packed_matrix", "RustMachine.Native.packed_term",
    "RustMachine.Native.packed_shape_bytes", "RustMachine.Native.packed_round_bytes",
    "RustMachine.Native.first_matrix_bytes",
    "RustMachine.Native.ExecutionFacts.occurred", "RustMachine.Native.vector_trace",
    "RustMachine.Native.ExecutionFacts.sample_log",
    "RustMachine.Native.ExecutionFacts.first_log",
    "RustMachine.Native.ExecutionFacts.sampled_points",
    "RustMachine.Native.ExecutionFacts.first_challenges",
    "RustMachine.Native.prime_suffix", "RustMachine.Native.points_suffix",
    "RustMachine.Native.first_suffix", "RustMachine.Native.firstValue_inj",
    "RustMachine.Native.exact_sequence", "RustMachine.Native.ExecutionFacts.sequence",
    "RustMachine.Native.Visits.at_member", "RustMachine.Native.ExecutionFacts.round_quiet",
    "RustMachine.Native.AtVisit.done", "RustMachine.Native.AtVisit.quiet",
    "RustMachine.Native.AtVisit.write", "RustMachine.Native.AtVisit.vector",
    "RustMachine.Native.ExecutionFacts.thread", "RustMachine.Native.ExecutionFacts.result",
    "RustMachine.Native.ExecutionFacts.ordered",
    "RustMachine.Native.ExecutionFacts.visits", "RustMachine.Native.Visits.head",
    "RustMachine.Native.Visits.tail",
    "RustMachine.Native.Branch.countTargets", "RustMachine.Native.Path.visitCount",
    "RustMachine.Native.Path.sample_order", "RustMachine.Native.Path.first_count",
    "RustMachine.Native.first_order",
    "RustMachine.Native.atomic_read", "RustMachine.Native.Path.take_test",
    "RustMachine.Native.Path.atomic",
    "RustMachine.Native.layerStart_inj", "RustMachine.Native.levels_result",
    "RustMachine.Native.Source.levels", "RustMachine.Native.Procedures.levels",
    "RustMachine.Native.levels_cons", "RustMachine.Native.levels_stop",
    "RustMachine.Native.levels_next", "RustMachine.Native.levels_trace",
    "RustMachine.Native.AtLayer.begin", "RustMachine.Native.AtLayer.next",
    "RustMachine.Native.ReadAt.layer_args",
    "RustMachine.Native.LayerStep.cubic_run", "RustMachine.Native.LayerStep.trace",
    "RustMachine.Native.ExecutionFacts.transition",
    "RustMachine.Native.coin_labelled", "RustMachine.Native.message_labelled",
    "RustMachine.Native.LayerStep.run",
    "RustMachine.Native.checked_layer",
    "RustMachine.Native.full_layer",
    "RustMachine.Native.layerValue_inj", "RustMachine.Native.layer_result",
    "RustMachine.Native.children_encoder", "RustMachine.Native.coin_log",
    "RustMachine.Native.message_log", "RustMachine.Native.cubic_parameters",
    "RustMachine.Native.layer_paths", "RustMachine.Native.ReadAt.cubic_claim",
    "RustMachine.Native.ReadAt.children_sent",
    "RustMachine.Native.cubicValue_inj", "RustMachine.Native.cubic_result",
    "RustMachine.Native.ExecutionFacts.cubics",
    "RustMachine.Native.write_extra", "RustMachine.Native.cubic_extra",
    "RustMachine.Native.cubic_suffix",
    "RustMachine.Native.cubic_events", "RustMachine.Native.WriteDraw.cubic_trace",
    "RustMachine.Native.cubic_order", "RustMachine.Native.ReadAt.cubic_argument",
    "RustMachine.Native.cubicItem_inj", "RustMachine.Native.cubicTerms_inj",
    "RustMachine.Native.tupleItem_inj", "RustMachine.Native.layerItem_inj",
    "RustMachine.Native.proofLayers_inj",
    "RustMachine.Native.top_result", "RustMachine.Native.Source.products_top",
    "RustMachine.Native.Procedures.products",
    "RustMachine.Native.ticket_inputs", "RustMachine.Native.WriteDraw.top_trace",
    "RustMachine.Native.announce_bytes", "RustMachine.Native.top_stop",
    "RustMachine.Native.top_next", "RustMachine.Native.top_cons",
    "RustMachine.Native.top_order", "RustMachine.Native.array_index",
    "RustMachine.Native.ReadAt.ticket_index", "RustMachine.Native.ReadAt.repeated_args",
    "RustMachine.Native.RepeatArgs.exact", "RustMachine.Native.ExecutionFacts.repeated",
    "RustMachine.Native.ExecutionFacts.child_at", "RustMachine.Native.exit_events",
    "RustMachine.Native.repeat_trace",
    "RustMachine.Native.repeat_stop", "RustMachine.Native.repeat_next",
    "RustMachine.Native.repeat_cons",
    "RustMachine.Native.ticketRows_inj", "RustMachine.Native.tupleConfig_inj",
    "RustMachine.Native.ReadAt.draw_args",
    "RustMachine.Native.consumed_tokens", "RustMachine.Native.rowSlices_inj",
    "RustMachine.Native.drawValue_inj", "RustMachine.Native.tuple_result",
    "RustMachine.Native.ExecutionFacts.tuple_draw",
    "RustMachine.Native.Movements.scalar_events", "RustMachine.Native.Movements.tuple_events",
    "RustMachine.Native.ExecutionFacts.tuple_log",
    "RustMachine.Native.no_first", "RustMachine.Native.tuple_order",
    "RustMachine.Native.draw_events",
    "RustMachine.Native.draw_extra", "RustMachine.Native.retry_extra",
    "RustMachine.Native.tuple_extra", "RustMachine.Native.tuple_suffix",
    "RustMachine.Native.point_result", "RustMachine.Native.Source.evaluation_point",
    "RustMachine.Native.Procedures.evaluation",
    "RustMachine.Native.point_queue_cons", "RustMachine.Native.point_feedback",
    "RustMachine.Native.ExecutionFacts.point_feedback",
    "RustMachine.Native.point_receipt", "RustMachine.Native.ExecutionFacts.point_challenge",
    "RustMachine.Native.ReadAt.challenge_input", "RustMachine.Native.ReadAt.point_input",
    "RustMachine.Native.challenge_path",
    "RustMachine.Native.consumed", "RustMachine.Native.sum_result",
    "RustMachine.Native.Source.whir_rounds", "RustMachine.Native.Procedures.quadratic",
    "RustMachine.Native.exit_trail", "RustMachine.Native.WriteDraw.queue",
    "RustMachine.Native.ExecutionFacts.sum_feedback",
    "RustMachine.Native.ReadAt.sum_argument", "RustMachine.Native.BoundVisits.sum_step",
    "RustMachine.Native.WriteDraw.follow", "RustMachine.Native.quadratic_order",
    "RustMachine.Native.Movements.tail",
    "RustMachine.Native.quadratic_bytes", "RustMachine.Native.sparse_bytes",
    "RustMachine.Native.typedPolys_inj", "RustMachine.Native.typedPairs_inj",
    "RustMachine.Native.sparse_challenge", "RustMachine.Native.sparse_step",
    "RustMachine.Native.sparse_loop", "RustMachine.Native.fully_consumed",
    "RustMachine.Native.quadratic_step", "RustMachine.Native.quadratic_loop",
    "RustMachine.Native.ReflectsFeedback.done", "RustMachine.Native.ReflectsFeedback.write",
    "RustMachine.Native.ReflectsFeedback.draw",
    "RustMachine.Native.ReadAt.open_slot", "RustMachine.Native.Movements.sent",
    "RustMachine.Native.Movements.drawn", "RustMachine.Native.Movements.ended",
    "RustMachine.Native.TrailSpan.next", "RustMachine.Native.TrailSpan.done",
    "RustMachine.Native.TrailSpan.write", "RustMachine.Native.reply_coefficients",
    "RustMachine.Native.TrailSpan.draw",
    "RustMachine.Native.TrailSpan.join", "RustMachine.Native.borrowed_data",
    "RustMachine.Native.TrailSpan.move", "RustMachine.Native.trail_span",
    "RustMachine.Native.Source.table_worker", "RustMachine.Native.Procedures.table_worker",
    "RustMachine.Native.worker_forward", "RustMachine.Native.worker_read",
    "RustMachine.Native.worker_replay",
    "RustMachine.Native.ReadAt.worker_leaf", "RustMachine.Native.ReadAt.worker_check",
    "RustMachine.Native.worker_path", "RustMachine.Native.worker_result",
    "RustMachine.Native.worker_ready",
    "RustMachine.Native.LeafFields.exact", "RustMachine.Native.Inside.leaves",
    "RustMachine.Native.Inside.leaf_replies", "RustMachine.Native.LeafReplies.loop_step",
    "RustMachine.Native.LeafReplies.finish",
    "RustMachine.Native.leafKey_inj", "RustMachine.Native.observed_leaf",
    "RustMachine.Native.observed_block",
    "RustMachine.Native.indices_len", "RustMachine.Native.ReadAt.table_leaf",
    "RustMachine.Native.Inside.table_block",
    "RustMachine.Native.block_route", "RustMachine.Native.Inside.table_site",
    "RustMachine.Native.Inside.column", "RustMachine.Native.Inside.base_block",
    "RustMachine.Native.Inside.lifted_block", "RustMachine.Native.Inside.plain_block",
    "RustMachine.Native.groupWords_inj", "RustMachine.Native.commitments_inj",
    "RustMachine.Native.roots_exact", "RustMachine.Native.Source.bound_roots",
    "RustMachine.Native.Procedures.roots",
    "RustMachine.Native.ExecutionFacts.root_replies", "RustMachine.Native.RootReplies.loop_step",
    "RustMachine.Native.RootReplies.finish",
    "RustMachine.Native.observed_slot", "RustMachine.Native.observed_lift",
    "RustMachine.Native.observed_plain", "RustMachine.Native.RootReplies.agree",
    "RustMachine.Native.root_sites", "RustMachine.Native.root_called",
    "RustMachine.Native.ReadAt.root_input",
    "RustMachine.Native.Inside.lift_root", "RustMachine.Native.Procedures.root_helpers",
    "RustMachine.Native.Inside.root",
    "RustMachine.Native.Inside.plain_root", "RustMachine.Native.Inside.bind_lift",
    "RustMachine.Native.Executed.straight", "RustMachine.Native.Executed.plain_mode",
    "RustMachine.Native.Executed.lift_mode", "RustMachine.Native.Executed.located",
    "RustMachine.Native.Inside.forward", "RustMachine.Native.Inside.single_closure",
    "RustMachine.Native.Inside.group_closure",
    "RustMachine.Native.only_one", "RustMachine.Native.two_calls",
    "RustMachine.Native.plain_bypass", "RustMachine.Native.Executed.bypass",
    "RustMachine.Native.one_root", "RustMachine.Native.Path.plain_mode",
    "RustMachine.Native.Path.lift_mode",
    "RustMachine.Native.Branch.decision", "RustMachine.Native.Path.guard",
    "RustMachine.Native.Path.guarded",
    "RustMachine.Native.letters_append", "RustMachine.Native.InstructionStep.letters",
    "RustMachine.Native.Instructions.letters", "RustMachine.Native.Branch.fixed",
    "RustMachine.Native.Path.straight",
    "RustMachine.Native.single_inj", "RustMachine.Native.group_inj",
    "RustMachine.Native.residues_inj", "RustMachine.Native.column_inj",
    "RustMachine.Native.base_inj", "RustMachine.Native.Inside.single",
    "RustMachine.Native.Inside.group",
    "RustMachine.Native.hashed_bytes", "RustMachine.Native.Executed.encoded",
    "RustMachine.Native.Inside.fixed_read", "RustMachine.Native.Inside.fixed_writer",
    "RustMachine.Native.Source.Accepts.facts", "RustMachine.Native.Inside.self",
    "RustMachine.Native.Inside.child", "RustMachine.Native.Inside.reads",
    "RustMachine.Native.Return.effects.reset", "RustMachine.Native.Inside.reset",
    "RustMachine.Native.trace_hash", "RustMachine.Native.digest_returned",
    "RustMachine.Native.issued_reply", "RustMachine.Native.issued_widen",
    "RustMachine.Native.Return.effects.whole", "RustMachine.Native.Return.effects.span",
    "RustMachine.Native.Source.opening", "RustMachine.Native.Procedures.ext",
    "RustMachine.Native.block_reply", "RustMachine.Native.multi_reply",
    "RustMachine.Native.opening_replies",
    "RustMachine.Native.block_unique", "RustMachine.Native.multi_unique",
    "RustMachine.Native.ReadAt.opening",
    "RustMachine.Native.ReadAt.supplied_at", "RustMachine.Native.ReadAt.open_block",
    "RustMachine.Native.ReadAt.open_check",
    "RustMachine.Native.Probe.Limited.requested", "RustMachine.Native.opening_domain",
    "RustMachine.Native.opening_inj", "RustMachine.Native.optionOpening_inj",
    "RustMachine.Native.opening_program", "RustMachine.Native.open_result",
    "RustMachine.Native.open_available",
    "RustMachine.Native.slice_finite", "RustMachine.Native.opening_finite",
    "RustMachine.Native.opened_hash", "RustMachine.Native.opened_step",
    "RustMachine.Native.opened_loop", "RustMachine.Native.opened_ready",
    "RustMachine.Native.Accepted.executed", "RustMachine.Native.ChildrenHave.child",
    "RustMachine.Native.Source.Accepts.children", "RustMachine.Native.ChildrenHave.multiproof",
    "RustMachine.Native.Call.block_digest", "RustMachine.Native.split_exit",
    "RustMachine.Native.Source.multiproof", "RustMachine.Native.Procedures.tree",
    "RustMachine.Native.lookup_reply", "RustMachine.Native.readNode_hash",
    "RustMachine.Native.node_replies",
    "RustMachine.Native.parent_key", "RustMachine.Native.ReadAt.parent_input",
    "RustMachine.Native.indicesOf_inj", "RustMachine.Native.leavesOf_inj",
    "RustMachine.Native.auxOf_inj", "RustMachine.Native.tree_program",
    "RustMachine.Native.tree_result", "RustMachine.Native.tree_available",
    "RustMachine.Native.unsigned_finite", "RustMachine.Native.branch_finite",
    "RustMachine.Native.branch_step", "RustMachine.Native.branch_loop",
    "RustMachine.Native.layer_step", "RustMachine.Native.layer_loop",
    "RustMachine.Native.branch_ready",
    "RustMachine.Native.Probe.collect_append", "RustMachine.Native.Probe.Frontier.proceed",
    "RustMachine.Native.Probe.exists_replay",
    "RustMachine.Native.Probe.Represents.empty", "RustMachine.Native.Probe.Represents.insert",
    "RustMachine.Native.Probe.recorded", "RustMachine.Native.Probe.replay",
    "RustMachine.Native.Probe.fill_supports", "RustMachine.Native.Probe.Needs.recover",
    "RustMachine.Native.Probe.Needs.schedule", "RustMachine.Native.Probe.Frontier.determined",
    "RustMachine.Native.Probe.Frontier.eval", "RustMachine.Native.Probe.finish_iff",
    "RustMachine.Native.Probe.collect_step",
    "RustMachine.Native.Probe.Frontier.common", "RustMachine.Native.Probe.Frontier.request",
    "RustMachine.Native.Probe.Frontier.transfer", "RustMachine.Native.Probe.Frontier.chain",
    "RustMachine.Native.Probe.Frontier.loop",
    "RustMachine.Native.exhausted_iff", "RustMachine.Native.issue_exact",
    "RustMachine.Native.Source.probed", "RustMachine.Native.Procedures.probed",
    "RustMachine.Native.Relates.shared", "RustMachine.Native.issue_step",
    "RustMachine.Native.issue_loop",
    "RustMachine.Native.issue_action", "RustMachine.Native.Issuing.reply",
    "RustMachine.Native.Feed.issuing", "RustMachine.Native.Path.issuing",
    "RustMachine.Native.issue_computed", "RustMachine.Native.ReadAt.binder_args",
    "RustMachine.Native.geometry_inj",
    "RustMachine.Native.Relates.pure", "RustMachine.Native.Relates.chain",
    "RustMachine.Native.Relates.common", "RustMachine.Native.Relates.loop",
    "RustMachine.Native.Procedures.manifest", "RustMachine.Native.Procedures.selected",
    "RustMachine.Native.Procedures.closed",
    "RustMachine.Native.valueList_inj", "RustMachine.Native.manifest_exact",
    "RustMachine.Native.selected_exact", "RustMachine.Native.closed_exact",
    "RustMachine.Native.Accepted.parameter_result", "RustMachine.Native.Accepted.context_reader",
    "RustMachine.Native.Accepted.manifest_reader",
    "RustMachine.Native.context_hit", "RustMachine.Native.Feed.index",
    "RustMachine.Native.Feed.take", "RustMachine.Native.parameter_call",
    "RustMachine.Native.Accepted.parameters",
    "RustMachine.Native.Enter.child_arg", "RustMachine.Native.position.point",
    "RustMachine.Native.ContextSite.targeted", "RustMachine.Native.ReadAt.parameter",
    "RustMachine.Native.Reproduces.same", "RustMachine.Native.Reproduces.chain",
    "RustMachine.Native.Reproduces.loop", "RustMachine.Native.ContextRefines.parameters",
    "RustMachine.Native.ContextRefines.oracles",
    "RustMachine.Native.ContextRefines.unique_sources",
    "RustMachine.Native.Return.computed", "RustMachine.Native.Accepted.computed",
    "RustMachine.Native.Ordered.accounted", "RustMachine.Native.Ordered.children",
    "RustMachine.Native.Accepted.context_at",
    "RustMachine.Native.read_steps", "RustMachine.Native.Return.effects.reads",
    "RustMachine.Native.Return.effects.steps", "RustMachine.Native.Return.buffers",
    "RustMachine.Native.Accepted.buffers_at",
    "RustMachine.Native.Ordered.prove", "RustMachine.Native.Accepted.facts",
    "RustMachine.Native.Return.facts.children", "RustMachine.Native.Accepted.establishes",
    "RustMachine.Native.Segment.account", "RustMachine.Native.Frame.completes",
    "RustMachine.Native.tree.completes", "RustMachine.Native.Accepted.ordered",
    "RustMachine.Native.chain_cons", "RustMachine.Native.chain_nil",
    "RustMachine.Native.three_letters", "RustMachine.Native.seed_letters",
    "RustMachine.Native.seed_trace", "RustMachine.Native.Source.seed",
    "RustMachine.Native.Procedures.seed",
    "RustMachine.Native.pair_encoder", "RustMachine.Native.pairs_encoder",
    "RustMachine.Native.top_encoder", "RustMachine.Native.seed_exact",
    "RustMachine.Native.Receipt.write", "RustMachine.Native.coefficients_reply",
    "RustMachine.Native.Movements.scalar",
    "RustMachine.Native.Source.taus", "RustMachine.Native.Procedures.taus",
    "RustMachine.Native.taus_exact", "RustMachine.Native.tau_sites",
    "RustMachine.Native.tau_args",
    "RustMachine.Native.before_return", "RustMachine.Native.Source.matrix",
    "RustMachine.Native.Procedures.matrix",
    "RustMachine.Native.answered_iff", "RustMachine.Native.acceptedReply_iff",
    "RustMachine.Native.matrix_exact",
    "RustMachine.Native.Movements.receive", "RustMachine.Native.Receipt.done",
    "RustMachine.Native.Receipt.vector", "RustMachine.Native.collect",
    "RustMachine.Native.collect_calls",
    "RustMachine.Native.Frame.routes", "RustMachine.Native.tree.routes",
    "RustMachine.Native.Accepted.profile", "RustMachine.Native.Accepted.effects",
    "RustMachine.Native.Source.acts",
    "RustMachine.Native.Enter.progress", "RustMachine.Native.Segment.progress",
    "RustMachine.Native.Path.debit_le", "RustMachine.Native.Progress.join",
    "RustMachine.Native.Inspect.cons", "RustMachine.Native.Return.effects.usingReads",
    "RustMachine.Native.procedure_table", "RustMachine.Native.source_coverage",
    "RustMachine.Native.Source.Accepts.outstanding_iff",
    "RustMachine.Native.arbitrary_source_return",
    "RustMachine.Native.Procedures.off", "RustMachine.Native.Procedures.loops",
    "RustMachine.Native.Procedures.installed", "RustMachine.Native.Procedures.provides",
    "RustMachine.Native.Procedures.tested", "RustMachine.Native.Source.resolved",
    "RustMachine.Native.Source.Accepts.valid_iff",
    "RustMachine.Native.Source.Accepts.verify_of_complete",
    "RustMachine.Native.Procedures.weights", "RustMachine.Native.Procedures.samples",
    "RustMachine.Native.ReadAt.sample_size", "RustMachine.Native.sample_shape",
    "RustMachine.Native.sample_path", "RustMachine.Native.Source.samples",
    "RustMachine.Native.sampled_data", "RustMachine.Native.samples_exact",
    "RustMachine.Native.sample_received", "RustMachine.Native.replace_sample",
    "RustMachine.Native.returned_ok", "RustMachine.Native.read_image",
    "RustMachine.Native.canonical", "RustMachine.Native.flag_inj",
    "RustMachine.Native.slice_inj", "RustMachine.Native.params_exact",
    "RustMachine.Native.weight_exact", "RustMachine.Native.Source.weights",
    "RustMachine.Native.Source.unselected", "RustMachine.Native.Source.finished",
    "RustMachine.Native.Source.tree_refines", "RustMachine.Native.Source.erase",
    "RustMachine.Native.Source.Accepts.native", "RustMachine.Native.Source.evaluation",
    "RustMachine.Native.Source.Accepts.values",
    "RustMachine.Native.Enter.refine", "RustMachine.Native.Dispatch.refine",
    "RustMachine.Native.Jobs.refine", "RustMachine.Native.Action.refine",
    "RustMachine.Native.Instructions.refine", "RustMachine.Native.Branch.refine",
    "RustMachine.Native.Path.refine",
    "RustMachine.Native.material_iff", "RustMachine.Native.Return.required",
    "RustMachine.Native.Machine.loops", "RustMachine.Native.loop_checks",
    "RustMachine.Native.Accepted.per_method", "RustMachine.Native.Accepted.visitors_checked",
    "RustMachine.Native.range_valid", "RustMachine.Native.range_preserves",
    "RustMachine.Native.Machine.covers", "RustMachine.Native.Machine.withoutParallel",
    "RustMachine.Native.RoundCode.transfer", "RustMachine.Native.Machine.combined",
    "RustMachine.Native.Dispatch.range", "RustMachine.Native.scheduled",
    "RustMachine.Native.Action.balanced", "RustMachine.Native.Instructions.balanced",
    "RustMachine.Native.Path.balanced", "RustMachine.Native.range_exact",
    "RustMachine.Native.Path.round_schedule", "RustMachine.Native.round_exact",
    "RustMachine.Native.RoundData.tuple", "RustMachine.Native.round_step",
    "RustMachine.Native.round_loop", "RustMachine.Native.RoundData.entry",
    "RustMachine.Native.iteration_driver", "RustMachine.Native.Machine.rounds",
    "RustMachine.Native.Machine.Agrees.feeds", "RustMachine.Native.Machine.Agrees.tests",
    "RustMachine.Native.Visitors.transfer", "RustMachine.Native.Machine.previous",
    "RustMachine.Native.ReadAt.round",
    "RustMachine.Native.Reached.exceptional_tag", "RustMachine.Native.Reached.normal",
    "RustMachine.Native.round_exit", "RustMachine.Native.round_collected",
    "RustMachine.Native.Via.no_call", "RustMachine.Native.Reached.round_count",
    "RustMachine.Native.ReadAt.slot_arg", "RustMachine.Native.ordered_slots",
    "RustMachine.Native.slot_inputs", "RustMachine.Native.values_seen",
    "RustMachine.Native.slots_exact",
    "RustMachine.Native.slot_body", "RustMachine.Native.SlotBlocks.execute",
    "RustMachine.Native.SlotBlocks.index", "RustMachine.Native.SlotBlocks.offset",
    "RustMachine.Native.SlotBlocks.reply",
    "RustMachine.Native.ReadAt.gate", "RustMachine.Native.gate_step",
    "RustMachine.Native.gates_loop", "RustMachine.Native.gates_exact",
    "RustMachine.Native.Foreign.field", "RustMachine.Native.Located.row_coin",
    "RustMachine.Native.row_step", "RustMachine.Native.rows_loop",
    "RustMachine.Native.rows_exact",
    "RustMachine.Native.Path.collected_vector", "RustMachine.Native.split_one",
    "RustMachine.Native.Path.one_vector",
    "RustMachine.Native.Machine.visitor_feeds", "RustMachine.Native.Machine.specialized",
    "RustMachine.Native.Enter.unmarked", "RustMachine.Native.Action.no_write",
    "RustMachine.Native.InstructionStep.no_write", "RustMachine.Native.Instructions.no_write",
    "RustMachine.Native.Branch.no_write", "RustMachine.Native.Path.no_write",
    "RustMachine.Native.Path.local_result", "RustMachine.Native.collected_loops",
    "RustMachine.Native.InstructionStep.untouched", "RustMachine.Native.Instructions.untouched",
    "RustMachine.Native.Via.same", "RustMachine.Native.Via.preserves",
    "RustMachine.Native.Via.error_return", "RustMachine.Native.gate_residual",
    "RustMachine.Native.gate_end", "RustMachine.Native.Reached.gate_count",
    "RustMachine.Native.Via.branch", "RustMachine.Native.Via.ret",
    "RustMachine.Native.Via.boolEnd", "RustMachine.Native.Via.selected",
    "RustMachine.Native.Via.off", "RustMachine.Native.InstructionStep.quietOp",
    "RustMachine.Native.Instructions.quietOps", "RustMachine.Native.InstructionStep.visit_one",
    "RustMachine.Native.Instructions.finalStep", "RustMachine.Native.Via.extra",
    "RustMachine.Native.InstructionStep.tested", "RustMachine.Native.Via.tested",
    "RustMachine.Native.Via.copied", "RustMachine.Native.Via.invoked",
    "RustMachine.Native.Reached.slot_count", "RustMachine.Native.Reached.row_count",
    "RustMachine.Native.Path.reached", "RustMachine.Native.Branch.incoming",
    "RustMachine.Native.Reached.before",
    "RustMachine.Native.stack_path", "RustMachine.Native.ReadAt.context",
    "RustMachine.Native.ret_eq", "RustMachine.Native.stack_stream",
    "RustMachine.Native.context_exact", "RustMachine.Native.Accepted.context",
    "RustMachine.Native.supplied_context",
    "RustMachine.Native.Foreign.wrote", "RustMachine.Native.Enter.input_bytes",
    "RustMachine.Native.Enter.open_arg", "RustMachine.Native.slice_clear",
    "RustMachine.Native.ReadAt.slice",
    "RustMachine.Native.context_parts", "RustMachine.Native.context_read",
    "RustMachine.Native.Machine.feeds_supply",
    "RustMachine.Native.Feed.one", "RustMachine.Native.Feed.append",
    "RustMachine.Native.Feed.result", "RustMachine.Native.Feed.next",
    "RustMachine.Native.ordinary.direct", "RustMachine.Native.Dispatch.feed",
    "RustMachine.Native.Jobs.feed", "RustMachine.Native.Action.feed",
    "RustMachine.Native.InstructionStep.feed", "RustMachine.Native.Instructions.feed",
    "RustMachine.Native.Branch.feed", "RustMachine.Native.Path.feed",
    "RustMachine.Native.Path.returns",
    "RustMachine.Native.Accepted.replayed", "RustMachine.Native.local_concrete",
    "RustMachine.Native.arbitrary_local_return",
    "RustMachine.Native.original_width", "RustMachine.Native.localWidths",
    "RustMachine.Native.initial_width", "RustMachine.Native.prepared_width",
    "RustMachine.Native.Accepted.widths", "RustMachine.Native.Accepted.local_checks",
    "RustMachine.Native.send_wrappers", "RustMachine.Native.send_detached",
    "RustMachine.Native.send_all",
    "RustMachine.Native.Kernel.parameters", "RustMachine.Native.Kernel.nand_count",
    "RustMachine.Native.Kernel.wired_count", "RustMachine.Native.Kernel.passed_count",
    "RustMachine.Native.send_parameters",
    "RustMachine.Native.rounded_bits", "RustMachine.Native.Kernel.shape_limit",
    "RustMachine.Native.column_limit", "RustMachine.Native.send_shapes",
    "RustMachine.Native.send_sumcheck", "RustMachine.Native.send_callbacks",
    "RustMachine.Native.send_coordinates", "RustMachine.Native.send_handoffs",
    "RustMachine.Native.Kernel.specification", "RustMachine.Native.Kernel.functions",
    "RustMachine.Native.Kernel.construction", "RustMachine.Native.Kernel.shape_copy",
    "RustMachine.Native.paired_fields", "RustMachine.Native.Kernel.shape_inputs",
    "RustMachine.Native.limited", "RustMachine.Native.eight", "RustMachine.Native.eightSquared",
    "RustMachine.Native.send_coins", "RustMachine.Native.send_vectors",
    "RustMachine.Native.Segment.link",
    "RustMachine.Native.Foreign.pure", "RustMachine.Native.Occurs.kernel",
    "RustMachine.Native.Segment.primitives",
    "RustMachine.Native.supplied_arg", "RustMachine.Native.Occurs.phase",
    "RustMachine.Native.Occurs.gate", "RustMachine.Native.Occurs.reduce",
    "RustMachine.Native.Occurs.equalities", "RustMachine.Native.Occurs.mix",
    "RustMachine.Runtime.Packets.sample_count", "RustMachine.Runtime.Packets.mix_count",
    "RustMachine.Runtime.Packets.fold_count",
    "RustMachine.Runtime.Packets.phase_set", "RustMachine.Runtime.Packets.reduced",
    "RustMachine.Runtime.Packets.reduced_width", "RustMachine.Runtime.Packets.callback_tuple",
    "RustMachine.Native.Located.tagged", "RustMachine.Native.hash_contract",
    "RustMachine.Native.Accepted.guarded", "RustMachine.Native.Accepted.domains",
    "RustMachine.Native.Accepted.residual", "RustMachine.Native.Accepted.recovery",
    "RustMachine.Native.tagged_column", "RustMachine.Native.tagged_base",
    "RustMachine.Native.tagged_bulk", "RustMachine.Native.tagged_one",
    "RustMachine.Native.tagged_group",
    "RustMachine.Native.HashInputs.initial", "RustMachine.Native.Located.single",
    "RustMachine.Native.Located.group", "RustMachine.Native.Located.inputs",
    "RustMachine.Native.fill_before", "RustMachine.Native.fill_slot",
    "RustMachine.Native.Occurs.tuple",
    "RustMachine.Runtime.Packets.flattened", "RustMachine.Runtime.Packets.typed_base",
    "RustMachine.Runtime.Packets.typed_lift", "RustMachine.Runtime.Packets.typed_column",
    "RustMachine.Runtime.Packets.typed_flat", "RustMachine.Runtime.Packets.plain_call",
    "RustMachine.Runtime.Packets.lift_root_call",
    "RustMachine.Runtime.Packets.header_codec", "RustMachine.Runtime.Packets.wire_bytes",
    "RustMachine.Runtime.Packets.bulk_result",
    "RustMachine.Runtime.Packets.fixed_result", "RustMachine.Runtime.Packets.base_call",
    "RustMachine.Runtime.Packets.lift_call", "RustMachine.Runtime.Packets.column_call",
    "RustMachine.Native.listed", "RustMachine.Native.Path.located",
    "RustMachine.Native.Located.same", "RustMachine.Native.Located.plain",
    "RustMachine.Native.Located.lift", "RustMachine.Native.Located.row",
    "RustMachine.Native.Located.literal", "RustMachine.Native.Occurs.message",
    "RustMachine.Native.tagged_byte", "RustMachine.Native.tagged_node",
    "RustMachine.Native.tagged_matrix", "RustMachine.Native.tagged_profile",
    "RustMachine.Native.tagged_extension", "RustMachine.Native.tagged_plain",
    "RustMachine.Native.tagged_lift",
    "RustMachine.Native.Segment.carries", "RustMachine.Native.Frame.carries",
    "RustMachine.Native.tree.carries", "RustMachine.Native.Call.distribute",
    "RustMachine.Native.Accepted.blocks", "RustMachine.Native.Accepted.bodies",
    "RustMachine.Native.kept", "RustMachine.Native.read_leaf", "RustMachine.Native.block_exact",
    "RustMachine.Native.Call.extension_digest", "RustMachine.Native.Occurs.fixed",
    "RustMachine.Native.block_path",
    "RustMachine.Native.Occurs.row", "RustMachine.Native.Call.details",
    "RustMachine.Native.Segment.occurs", "RustMachine.Native.Occurs.called",
    "RustMachine.Native.Foreign.digest", "RustMachine.Native.Occurs.reset",
    "RustMachine.Runtime.Packets.leaf_call", "RustMachine.Runtime.Packets.row_formed",
    "RustMachine.Runtime.Packets.row_block",
    "RustMachine.Native.Path.order", "RustMachine.Native.Frame.separates",
    "RustMachine.Native.tree.separates", "RustMachine.Native.Accepted.separated",
    "RustMachine.Native.Enter.owners", "RustMachine.Native.Segment.separated",
    "RustMachine.Native.no_update", "RustMachine.Native.hash_message",
    "RustMachine.Native.foreign_owners",
    "RustMachine.Native.Owners.empty", "RustMachine.Native.Owners.forget",
    "RustMachine.Native.Owners.reset", "RustMachine.Native.Owners.domain",
    "RustMachine.Native.Owners.write", "RustMachine.Native.Owners.absorb",
    "RustMachine.Native.Accepted.buffers", "RustMachine.Native.Accepted.remaining",
    "RustMachine.Native.Accepted.replay",
    "RustMachine.Native.Encoded.piece", "RustMachine.Native.Encoded.profile",
    "RustMachine.Native.bytes_exact", "RustMachine.Native.written",
    "RustMachine.Native.Accepted.writes",
    "RustMachine.Native.foreign_update", "RustMachine.Native.Encoded.input",
    "RustMachine.Native.Encoded.fixed", "RustMachine.Native.Encoded.node",
    "RustMachine.Native.supplied_message", "RustMachine.Native.Enter.written",
    "RustMachine.Native.Segment.encoded",
    "RustMachine.Runtime.Packets.opaque_pair", "RustMachine.Runtime.Packets.written",
    "RustMachine.Runtime.Packets.bytes_inj", "RustMachine.Runtime.Packets.data_inj",
    "RustMachine.Runtime.Packets.sextics_inj", "RustMachine.Runtime.Packets.piece_inj",
    "RustMachine.Runtime.Packets.profile_inj", "RustMachine.Runtime.Packets.shown",
    "RustMachine.Runtime.Packets.extension_bytes",
    "RustMachine.Runtime.Packets.descriptor_bytes",
    "RustMachine.Runtime.Packets.decoded", "RustMachine.Runtime.Packets.success",
    "RustMachine.Runtime.Packets.node_updates", "RustMachine.Runtime.Packets.node_result",
    "RustMachine.Native.destinations", "RustMachine.Native.Accepted.assigned",
    "RustMachine.Native.Return.link", "RustMachine.Native.Accepted.linked",
    "RustMachine.Native.Segment.destinations", "RustMachine.Native.Segment.preserves",
    "RustMachine.Native.Frame.preserves", "RustMachine.Native.tree.preserves",
    "RustMachine.Native.Call.records",
    "RustMachine.Native.Action.segment", "RustMachine.Native.InstructionStep.segment",
    "RustMachine.Native.Instructions.segment", "RustMachine.Native.Branch.segment",
    "RustMachine.Native.Path.segment",
    "RustMachine.Native.Segment.append", "RustMachine.Native.Enter.segment",
    "RustMachine.Native.Dispatch.segment", "RustMachine.Native.Jobs.segment",
    "RustMachine.Runtime.prior",
    "RustMachine.Native.Request.profile", "RustMachine.Native.Accepted.checked",
    "RustMachine.Native.returned_arg", "RustMachine.Native.positive",
    "RustMachine.Native.localUses", "RustMachine.Native.Accepted.labels",
    "RustMachine.Native.Frame.transfer", "RustMachine.Native.tree.transfer",
    "RustMachine.Native.Call.transfer",
    "RustMachine.Native.Action.transfer", "RustMachine.Native.InstructionStep.transfer",
    "RustMachine.Native.Instructions.transfer", "RustMachine.Native.Branch.transfer",
    "RustMachine.Native.Path.transfer",
    "RustMachine.Native.Transfer.empty", "RustMachine.Native.Transfer.append",
    "RustMachine.Native.Enter.transfer", "RustMachine.Native.Dispatch.transfer",
    "RustMachine.Native.Jobs.transfer",
    "RustMachine.Native.recorded", "RustMachine.Native.Path.facts",
    "RustMachine.Native.Path.passed",
    "RustMachine.Native.Branch.reads", "RustMachine.Native.Path.reads",
    "RustMachine.Native.Action.stored", "RustMachine.Native.InstructionStep.reads",
    "RustMachine.Native.Instructions.reads",
    "RustMachine.Native.Action.reads", "RustMachine.Native.Action.payload",
    "RustMachine.Native.Action.advance",
    "RustMachine.Native.event_reply", "RustMachine.Native.Enter.reads",
    "RustMachine.Native.Dispatch.reads", "RustMachine.Native.Jobs.reads",
    "RustMachine.Native.Passed.split", "RustMachine.Native.Passed.one",
    "RustMachine.Native.Accepted.live", "RustMachine.Native.Accepted.reconstructed",
    "RustMachine.Native.concrete", "RustMachine.Native.arbitrary_return",
    "RustMachine.Native.origin_eq", "RustMachine.Native.new_session",
    "RustMachine.Native.Accepted.verify",
    "RustMachine.Native.Frame.simulate", "RustMachine.Native.unfolded",
    "RustMachine.Native.Call.simulate",
    "RustMachine.Native.Path.simulate",
    "RustMachine.Native.Branch.simulate", "RustMachine.Native.trailer.tested",
    "RustMachine.Native.Exit.simulate",
    "RustMachine.Native.Branch.credit",
    "RustMachine.Native.thenRun", "RustMachine.Native.Instructions.simulate",
    "RustMachine.Native.compared", "RustMachine.Native.InstructionStep.simulate",
    "RustMachine.Native.Action.simulate",
    "RustMachine.Native.Dispatch.simulate", "RustMachine.Native.Jobs.simulate",
    "RustMachine.Native.Enter.simulate",
    "RustMachine.Native.Sim.refl", "RustMachine.Native.Sim.map", "RustMachine.Native.Sim.more",
    "RustMachine.Native.Sim.compose",
    "RustMachine.Native.joined", "RustMachine.Native.Foreign.result",
    "RustMachine.Native.Checked.send", "RustMachine.Native.Checked.close",
    "RustMachine.Native.sent",
    "RustMachine.Native.quiet", "RustMachine.Native.compute", "RustMachine.Native.advance_eq",
    "RustMachine.Native.Foreign.simulate",
    "RustMachine.Unlogged.held", "RustMachine.Unlogged.untouched",
    "RustMachine.Unlogged.receiver",
    "RustMachine.Unlogged.Hash.names", "RustMachine.Unlogged.digest",
    "RustMachine.Unlogged.Hash.called", "RustMachine.Unlogged.Hash.simulate",
    "RustMachine.Unlogged.Method.names", "RustMachine.Unlogged.disjoint",
    "RustMachine.Unlogged.permission", "RustMachine.Unlogged.Method.simulate",
    "RustMachine.Unlogged.change", "RustMachine.Unlogged.spent",
    "RustMachine.Unlogged.exact_fields", "RustMachine.Unlogged.reported",
    "RustMachine.Unlogged.Method.price",
    "RustMachine.Unlogged.Method.lift",
    "RustMachine.Unlogged.sampled_parent", "RustMachine.Unlogged.sampled_child",
    "RustMachine.Unlogged.finished", "RustMachine.Unlogged.classical",
    "RustMachine.Unlogged.identified",
    "RustMachine.Unlogged.zero", "RustMachine.Unlogged.extension_done",
    "RustMachine.Unlogged.checkpoint", "RustMachine.Unlogged.forked",
    "RustMachine.Unlogged.zeros", "RustMachine.Unlogged.buffer", "RustMachine.Unlogged.lookup",
    "RustMachine.Unlogged.startup", "RustMachine.Unlogged.post",
    "RustMachine.Unlogged.scalar",
    "RustMachine.Unlogged.field", "RustMachine.Unlogged.abi", "RustMachine.Unlogged.usize",
    "RustMachine.Unlogged.prime",
    "RustMachine.Unlogged.pair", "RustMachine.Unlogged.bind", "RustMachine.Unlogged.effect",
    "RustMachine.Unlogged.span", "RustMachine.Unlogged.appendOne_done",
    "RustMachine.Unlogged.written", "RustMachine.Unlogged.room",
    "RustMachine.Unlogged.main_sized", "RustMachine.Unlogged.prime_sized",
    "RustMachine.Unlogged.ext_sized", "RustMachine.Unlogged.scalar_sized",
    "RustMachine.Runtime.executed", "RustMachine.Runtime.concrete",
    "RustMachine.Runtime.arbitrary_execution",
    "RustMachine.Runtime.profile_eq", "RustMachine.Runtime.arguments_eq",
    "RustMachine.Runtime.public_method", "RustMachine.Runtime.begin_loc",
    "RustMachine.Runtime.verified",
    "RustMachine.Runtime.observed", "RustMachine.Runtime.finite_call",
    "RustMachine.Runtime.call_returns",
    "RustMachine.Runtime.ExtendsCalls.poll", "RustMachine.Runtime.ExtendsCalls.perform",
    "RustMachine.Runtime.ExtendsCalls.instruction", "RustMachine.Runtime.ExtendsCalls.block",
    "RustMachine.Runtime.ExtendsCalls.jump", "RustMachine.Runtime.ExtendsCalls.leave",
    "RustMachine.Runtime.ExtendsCalls.blocks", "RustMachine.Runtime.ExtendsCalls.frame",
    "RustMachine.Runtime.monotone",
    "RustMachine.Runtime.Extends.refl", "RustMachine.Runtime.Extends.stop",
    "RustMachine.Runtime.Extends.trans", "RustMachine.Runtime.Extends.seq",
    "RustMachine.Runtime.Extends.transform", "RustMachine.Runtime.Extends.restrict",
    "RustMachine.Runtime.Extends.past", "RustMachine.Runtime.Extends.thenRun",
    "RustMachine.Runtime.ExtendsCalls.invoke", "RustMachine.Runtime.ExtendsCalls.enter",
    "RustMachine.Runtime.ExtendsCalls.workers", "RustMachine.Runtime.ExtendsCalls.jobs",
    "RustMachine.Runtime.attached", "RustMachine.Runtime.ordinary",
    "RustMachine.Runtime.frame_returns", "RustMachine.Runtime.realized",
    "RustMachine.Runtime.entered_frame", "RustMachine.Runtime.returned_call",
    "RustMachine.Runtime.Route.done", "RustMachine.Runtime.Route.combine",
    "RustMachine.Runtime.routed",
    "RustMachine.Runtime.jumped", "RustMachine.Runtime.left",
    "RustMachine.Runtime.combined", "RustMachine.Runtime.in_block",
    "RustMachine.Runtime.bank_updated", "RustMachine.Runtime.at_instruction",
    "RustMachine.Runtime.outcome_output", "RustMachine.Runtime.polled",
    "RustMachine.Runtime.performed",
    "RustMachine.Runtime.Executed.none", "RustMachine.Runtime.Executed.join",
    "RustMachine.Runtime.worked", "RustMachine.Runtime.assigned",
    "RustMachine.Runtime.invoked", "RustMachine.Runtime.entered",
    "RustMachine.Runtime.Effects.nil", "RustMachine.Runtime.walk",
    "RustMachine.Runtime.Effects.join", "RustMachine.Runtime.Effects.merge",
    "RustMachine.Runtime.Effects.method", "RustMachine.Runtime.Effects.foreign",
    "RustMachine.Sequential.methodReport", "RustMachine.Sequential.called",
    "RustMachine.Sequential.messageReport", "RustMachine.Sequential.counted",
    "RustMachine.Sequential.sampleReport", "RustMachine.Sequential.valuesReport",
    "RustMachine.Sequential.extensionReport", "RustMachine.Sequential.bufferReport",
    "RustMachine.Sequential.abi_read", "RustMachine.Sequential.digest_read",
    "RustMachine.Sequential.resetReport", "RustMachine.Sequential.hashReport",
    "RustMachine.Sequential.createReport", "RustMachine.Sequential.sendReport",
    "RustMachine.Sequential.borrowReport", "RustMachine.Sequential.releaseReport",
    "RustMachine.Sequential.observeReport",
    "RustMachine.Sequential.vectorReport", "RustMachine.Sequential.scalarReport",
    "RustMachine.Sequential.bytesReport",
    "RustMachine.Sequential.sliced", "RustMachine.Sequential.appended",
    "RustMachine.Sequential.written", "RustMachine.Sequential.bytesRead",
    "RustMachine.Sequential.fieldRead",
    "RustMachine.Sequential.visit", "RustMachine.Sequential.earlier",
    "RustMachine.Sequential.compile_frames",
    "RustMachine.Sequential.fixed", "RustMachine.Sequential.completed",
    "RustMachine.Sequential.Completion.done", "RustMachine.Sequential.Before.refl",
    "RustMachine.Sequential.Before.trans", "RustMachine.Sequential.Reads.advances",
    "RustMachine.Sequential.Computation.restricted",
    "RustMachine.Sequential.Computation.transformed", "RustMachine.Sequential.Computation.bound",
    "RustMachine.Sequential.Computation.returned", "RustMachine.Sequential.Computation.stopped",
    "RustMachine.Sequential.Computation.issued",
    "RustMachine.Sequential.Computation.sequenced",
    "RustMachine.Sequential.Reads.join", "RustMachine.Sequential.Reads.extendsLog",
    "RustMachine.Sequential.Diverge.extend", "RustMachine.Sequential.heads",
    "RustMachine.Sequential.causal",
    "RustMachine.ProjectedRun.live_iff", "RustMachine.ProjectedRun.live_execution",
    "RustMachine.ProjectedRun.live_verified", "RustMachine.ProjectedRun.live_proofs",
    "RustMachine.Instrument.forgotten", "RustMachine.Instrument.Walk.forgotten",
    "RustMachine.Instrument.unaffected", "RustMachine.Instrument.recorded",
    "RustMachine.Instrument.Frame.forget", "RustMachine.Instrument.frame",
    "RustMachine.Instrument.map",
    "RustMachine.Instrument.on_child", "RustMachine.Instrument.recorded_fork",
    "RustMachine.Instrument.recorded_finish", "RustMachine.Instrument.Invocation.misses",
    "RustMachine.Instrument.observed",
    "RustMachine.Instrument.recorded_write", "RustMachine.Instrument.recorded_bytes",
    "RustMachine.Instrument.recorded_vector", "RustMachine.Instrument.recorded_scalar",
    "RustMachine.Instrument.startup", "RustMachine.Instrument.sent",
    "RustMachine.Instrument.vector", "RustMachine.Instrument.scalar",
    "RustMachine.Instrument.opened", "RustMachine.Instrument.closed",
    "RustMachine.Instrument.Invocation.emitted",
    "RustMachine.Instrument.retained", "RustMachine.Instrument.log_eq",
    "RustMachine.Instrument.prime_mode", "RustMachine.Instrument.scalar_mode",
    "RustMachine.Instrument.closing_id",
    "RustMachine.Instrument.vector_agreement", "RustMachine.Instrument.scalar_agreement",
    "RustMachine.Instrument.fork_agreement", "RustMachine.Instrument.finish_agreement",
    "RustMachine.Instrument.Agreement.left", "RustMachine.Instrument.Agreement.right",
    "RustMachine.Instrument.together", "RustMachine.Instrument.composition",
    "RustMachine.Instrument.message_agreement",
    "RustMachine.Instrument.traced", "RustMachine.Instrument.erased",
    "RustMachine.Instrument.constructor_eq", "RustMachine.Instrument.bytes_eq",
    "RustMachine.ProjectedRun.Normal.descriptor", "RustMachine.ProjectedRun.fresh",
    "RustMachine.ProjectedRun.Normal.live_api", "RustMachine.ProjectedRun.Normal.constructed",
    "RustMachine.Transcript.ordered", "RustMachine.Transcript.invoked",
    "RustMachine.Transcript.checked",
    "RustMachine.Transcript.field_access", "RustMachine.Transcript.profile_read",
    "RustMachine.Transcript.Journey.trans", "RustMachine.Transcript.Journey.steps",
    "RustMachine.Transcript.Visit.keeps", "RustMachine.Transcript.Journey.keeps",
    "RustMachine.Transcript.Visit.creating", "RustMachine.Transcript.Journey.creation",
    "RustMachine.Transcript.Visit.created", "RustMachine.Transcript.Journey.initialized",
    "RustMachine.Transcript.classical", "RustMachine.Transcript.loan",
    "RustMachine.Transcript.activated", "RustMachine.Transcript.created",
    "RustMachine.Transcript.applied",
    "RustMachine.Transcript.digest_quiet", "RustMachine.Transcript.Quiet.untouched",
    "RustMachine.Transcript.passive", "RustMachine.Transcript.silence",
    "RustMachine.Transcript.untouched", "RustMachine.Transcript.ignored",
    "RustMachine.Transcript.carried", "RustMachine.Transcript.initial",
    "RustMachine.Transcript.exported",
    "RustMachine.Transcript.constructed",
    "RustMachine.Transcript.snapshot", "RustMachine.Transcript.forked",
    "RustMachine.Transcript.joined",
    "RustMachine.Transcript.prime_vector", "RustMachine.Transcript.extension_call",
    "RustMachine.Transcript.scalar",
    "RustMachine.Transcript.checkpoint", "RustMachine.Transcript.Effect.push",
    "RustMachine.Transcript.Span.write", "RustMachine.Transcript.Effect.sample",
    "RustMachine.Transcript.written", "RustMachine.Transcript.drawn",
    "RustMachine.Transcript.Span.append", "RustMachine.Transcript.move",
    "RustMachine.Transcript.recover_span", "RustMachine.Transcript.Span.empty",
    "RustMachine.Transcript.Span.head", "RustMachine.Transcript.Span.single",
    "RustMachine.Transcript.bytes_inj", "RustMachine.Transcript.field_profile",
    "RustMachine.Transcript.finish_profile", "RustMachine.Transcript.Effect.identifiers",
    "RustMachine.Transcript.Span.identifiers", "RustMachine.Transcript.identified",
    "RustMachine.ProjectedRun.valid_book", "RustMachine.ProjectedRun.primary",
    "RustMachine.ProjectedRun.Normal.transcripts",
    "RustMachine.ProjectedRun.Normal.main_returned",
    "RustMachine.Loans.propagated", "RustMachine.Loans.threaded",
    "RustMachine.Loans.unchanged_step", "RustMachine.Loans.unchanged",
    "RustMachine.Loans.mutation", "RustMachine.Loans.emitted", "RustMachine.Loans.access",
    "RustMachine.Loans.classical",
    "RustMachine.no_transfer",
    "RustMachine.ProjectedRun.Normal.reconstructed", "RustMachine.ProjectedRun.cost",
    "RustMachine.ProjectedRun.all_proofs",
    "RustMachine.ProjectedRun.raw_return", "RustMachine.ProjectedRun.raw_complete",
    "RustMachine.ProjectedRun.normal_iff", "RustMachine.ProjectedRun.Normal.accepted",
    "RustMachine.ProjectedRun.replayed", "RustMachine.ProjectedRun.checked",
    "RustMachine.ProjectedRun.arbitrary_proof", "RustMachine.ProjectedRun.arbitrary_decode",
    "RustMachine.ProjectedRun.pq128",
    "RustMachine.ProjectedRun.generator", "RustMachine.ProjectedRun.evaluated",
    "RustMachine.consume_suffix", "RustMachine.coin_suffix", "RustMachine.begin_suffix",
    "RustMachine.SourceHashes.Body.bindings", "RustMachine.SourceHashes.Body.projection",
    "RustMachine.Callbacks.present", "RustMachine.Callbacks.recorded",
    "RustMachine.Callbacks.represented", "RustMachine.Callbacks.bound",
    "RustMachine.Callbacks.worked",
    "RustMachine.Callbacks.same_block", "RustMachine.Callbacks.hashed",
    "RustMachine.Callbacks.checked", "RustMachine.Callbacks.authenticated",
    "RustMachine.Callbacks.found", "RustMachine.Callbacks.verified",
    "RustMachine.Callbacks.sampled",
    "RustMachine.Running.incorrect", "RustMachine.Running.concrete",
    "RustMachine.Running.arbitrary_return", "RustMachine.Running.arbitrary_decode",
    "RustMachine.Running.pq128",
    "RustMachine.Running.measured_iff", "RustMachine.Running.overrun",
    "RustMachine.Running.Accepted.measured", "RustMachine.Running.Accepted.budget",
    "RustMachine.Running.Accepted.replay", "RustMachine.Running.Accepted.agree",
    "RustMachine.Running.Accepted.checked",
    "RustMachine.Running.protocol_bytes", "RustMachine.Running.initialized",
    "RustMachine.Running.starts", "RustMachine.Running.prepared",
    "RustMachine.Running.evaluatedTo", "RustMachine.Running.result_unique",
    "RustMachine.Running.frame", "RustMachine.Running.calculated",
    "RustMachine.Running.sound", "RustMachine.Running.Advances.steps", "RustMachine.Running.add",
    "RustMachine.Running.Advances.trans", "RustMachine.Running.stopped",
    "RustMachine.Running.terminal", "RustMachine.Running.unique",
    "RustMachine.Running.continuing", "RustMachine.Running.exact_steps",
    "RustMachine.Running.mapped", "RustMachine.Running.evaluated",
    "RustMachine.Running.complete", "RustMachine.Running.exactly",
    "RustMachine.Release.coveredWidth", "RustMachine.Release.fitsWidth",
    "RustMachine.Release.every_return", "RustMachine.Release.result_or_evidence",
    "RustMachine.SourceHashes.launch", "RustMachine.SourceHashes.local_context",
    "RustMachine.SourceHashes.interpreted", "RustMachine.SourceHashes.execution",
    "RustMachine.SourceHashes.skip", "RustMachine.SourceHashes.slotRead_valid",
    "RustMachine.SourceHashes.slot_loop", "RustMachine.SourceHashes.slots",
    "RustMachine.SourceHashes.write_through", "RustMachine.SourceHashes.writes_stack",
    "RustMachine.SourceHashes.stack_input", "RustMachine.SourceHashes.stack_reset",
    "RustMachine.SourceHashes.stack",
    "RustMachine.SourceHashes.steps", "RustMachine.SourceHashes.issued",
    "RustMachine.SourceHashes.matrix", "RustMachine.SourceHashes.exact_order",
    "RustMachine.SourceHashes.plain",
    "RustMachine.Borrowed.location", "RustMachine.Borrowed.Buffers.bindings",
    "RustMachine.Borrowed.interpreted", "RustMachine.Borrowed.execution",
    "RustMachine.Borrowed.node_encoded", "RustMachine.Borrowed.internal_updates",
    "RustMachine.Borrowed.EffectsAt.internal", "RustMachine.Borrowed.EffectsAt.node",
    "RustMachine.Borrowed.fixed_encoded", "RustMachine.Borrowed.matrix_encoded",
    "RustMachine.Borrowed.profile_encoded", "RustMachine.Borrowed.EffectsAt.profile_id",
    "RustMachine.Borrowed.EffectsAt.parameters", "RustMachine.Borrowed.EffectsAt.extension",
    "RustMachine.Borrowed.foreign_reset", "RustMachine.Borrowed.EffectsAt.value",
    "RustMachine.Borrowed.EffectsAt.read", "RustMachine.Borrowed.Direct.exact",
    "RustMachine.Borrowed.EffectsAt.not_other", "RustMachine.Borrowed.EffectsAt.profile",
    "RustMachine.Borrowed.writes_result", "RustMachine.Borrowed.fixed_output",
    "RustMachine.Borrowed.EffectsAt.fixed", "RustMachine.Borrowed.EffectsAt.matrix",
    "RustMachine.Borrowed.EffectsAt.descriptor",
    "RustMachine.Borrowed.Edit.emission", "RustMachine.Borrowed.Walk.entry",
    "RustMachine.Borrowed.EffectsAt.recovers", "RustMachine.Borrowed.Edit.created",
    "RustMachine.Borrowed.Edit.updated", "RustMachine.Borrowed.Edit.returned",
    "RustMachine.Borrowed.Walk.head", "RustMachine.Borrowed.invoked",
    "RustMachine.Borrowed.Walk.hash",
    "RustMachine.Release.failure", "RustMachine.Release.concrete", "RustMachine.Release.bound",
    "RustMachine.Release.arbitrary_proof", "RustMachine.Release.pq128",
    "RustMachine.Release.arbitrary_decode",
    "RustMachine.Release.stopped", "RustMachine.Release.ReturnsOk.built",
    "RustMachine.Release.ReturnsOk.checked",
    "RustMachine.Release.resolves",
    "RustMachine.Frames.total", "RustMachine.Frames.issued",
    "RustMachine.Frames.External.observed", "RustMachine.Frames.checked_run",
    "RustMachine.Frames.Methods.verifiedBindings",
    "RustMachine.Frames.reported", "RustMachine.Frames.borrowed", "RustMachine.Frames.compared",
    "RustMachine.Frames.grouped", "RustMachine.Frames.bundle_injective",
    "RustMachine.Frames.parameters", "RustMachine.Frames.profile_field",
    "RustMachine.Frames.Functions.applied",
    "RustMachine.Frames.group_fields",
    "RustMachine.Frames.radix_injective", "RustMachine.Frames.configuration",
    "RustMachine.Frames.digit_count", "RustMachine.Frames.key_count",
    "RustMachine.Frames.special_mode",
    "RustMachine.Frames.Methods.attached", "RustMachine.Frames.Methods.semantics",
    "RustMachine.Frames.KeyColumns.length", "RustMachine.Frames.columns",
    "RustMachine.Frames.Methods.returned",
    "RustMachine.gate_valid",
    "radices.checked_loop", "radices.checked_count", "radices.selected", "radices.converted",
    "radices.digits", "radices.small_radix", "radices.new_fields", "radices.switching",
    "radices.switch_count", "radices.times", "radices.rounded_ok", "radices.rotation",
    "RustMachine.Operators.digest", "RustMachine.Operators.suite", "RustMachine.Operators.zero",
    "RustMachine.Operators.same",
    "RustMachine.Hooks.written", "RustMachine.Hooks.Sent.record",
    "RustMachine.built_concrete", "RustMachine.built_bound", "RustMachine.arbitrary_built",
    "RustMachine.built_pq128", "RustMachine.arbitrary_built_decode",
    "RustMachine.BuiltAccepts.refines", "RustMachine.BuiltAccepts.checked",
    "RustMachine.Assembly.shape", "RustMachine.Assembly.digests", "RustMachine.Assembly.at_slot",
    "RustMachine.Assembly.supplied", "RustMachine.Assembly.assembled",
    "RustMachine.Assembly.prepared",
    "RustMachine.Shake.New.record", "RustMachine.Shake.Update.record",
    "RustMachine.Shake.reset_issued", "RustMachine.Shake.Output.verified",
    "RustMachine.Shake.Output.record",
    "RustMachine.Shake.transcript_eq", "RustMachine.Shake.empty", "RustMachine.Shake.update",
    "RustMachine.Shake.reset_eq", "RustMachine.Shake.absorbed",
    "RustMachine.DrawKeys.projected", "RustMachine.DrawKeys.long", "RustMachine.DrawKeys.source",
    "RustMachine.DrawKeys.Called.ranked",
    "RustMachine.DrawKeys.perm", "RustMachine.DrawKeys.increasing",
    "RustMachine.DrawKeys.canonical", "RustMachine.DrawKeys.bound", "RustMachine.DrawKeys.lex",
    "RustMachine.DrawKeys.injective", "RustMachine.DrawKeys.compact_sort",
    "RustMachine.DrawKeys.full_sort",
    "RustMachine.DrawKeys.plain_keys", "RustMachine.DrawKeys.plain_read",
    "RustMachine.DrawKeys.down", "RustMachine.DrawKeys.small_keys",
    "RustMachine.DrawKeys.small_read",
    "RustMachine.DrawKeys.enumerated", "RustMachine.DrawKeys.exhausted",
    "RustMachine.DrawKeys.copied", "RustMachine.DrawKeys.sequence",
    "RustMachine.DrawKeys.limit", "RustMachine.DrawKeys.next", "RustMachine.DrawKeys.stop",
    "RustMachine.DrawKeys.width", "RustMachine.DrawKeys.compact",
    "RustMachine.Coefficients.observed", "RustMachine.Coefficients.traced",
    "RustMachine.Coefficients.Observed.samples", "RustMachine.Coefficients.scalar_member",
    "RustMachine.Coefficients.vector_member",
    "RustMachine.Coefficients.valid", "RustMachine.Coefficients.recover",
    "RustMachine.Coefficients.converted", "RustMachine.Coefficients.scalar",
    "RustMachine.Coefficients.prime_vector", "RustMachine.Coefficients.start_child",
    "RustMachine.Coefficients.unroll", "RustMachine.Coefficients.native",
    "RustMachine.Coefficients.fill", "RustMachine.Coefficients.assembled",
    "RustMachine.Coefficients.empty", "RustMachine.Coefficients.single",
    "RustMachine.Coefficients.order", "RustMachine.Coefficients.scalar_run",
    "RustMachine.Coefficients.advance_range", "RustMachine.Coefficients.last_range",
    "RustMachine.Coefficients.prime_loop_run", "RustMachine.Coefficients.prime_run",
    "RustMachine.Monomial.Reached.empty_or_table", "RustMachine.Monomial.Lookup.exact",
    "RustMachine.Monomial.agrees",
    "RustMachine.Monomial.component", "RustMachine.Monomial.converted",
    "RustMachine.Monomial.extended", "RustMachine.Monomial.completes",
    "RustMachine.Monomial.cell_run", "RustMachine.Monomial.row_run",
    "RustMachine.Monomial.whole_run", "RustMachine.Monomial.generated",
    "RustMachine.Monomial.reduced128", "RustMachine.Monomial.reduced160",
    "RustMachine.Monomial.reduction", "RustMachine.Monomial.accumulation",
    "RustMachine.Monomial.scaling", "RustMachine.Monomial.accumulates",
    "RustMachine.Monomial.scales", "RustMachine.Monomial.complete_mul",
    "RustMachine.Monomial.product",
    "RustMachine.Monomial.digit_bytes", "RustMachine.Monomial.row_bytes",
    "RustMachine.Monomial.table_bytes", "RustMachine.Monomial.built",
    "RustMachine.Monomial.table_eq",
    "RustMachine.Monomial.times", "RustMachine.Monomial.unit", "RustMachine.Monomial.canon",
    "RustMachine.Monomial.coordinate", "RustMachine.Monomial.tick", "RustMachine.Monomial.halt",
    "RustMachine.Monomial.extend", "RustMachine.Monomial.read_at",
    "RustMachine.Monomial.iterate",
    "RustMachine.channel_concrete", "RustMachine.channel_bound", "RustMachine.arbitrary_channel",
    "RustMachine.channel_pq128", "RustMachine.arbitrary_channel_decode",
    "RustMachine.observed_run", "RustMachine.ChannelAccepts.refines",
    "RustMachine.ChannelAccepts.checked",
    "RustMachine.Hooks.Draw.record", "RustMachine.Hooks.Vector.record",
    "RustMachine.Hooks.Bytes.record", "RustMachine.Hooks.Child.record",
    "RustMachine.Hooks.created", "RustMachine.Hooks.recorded",
    "RustMachine.Hooks.copy_label", "RustMachine.Hooks.start_child",
    "RustMachine.Hooks.different", "RustMachine.Hooks.finished",
    "RustMachine.Hooks.table_data", "RustMachine.Hooks.characteristic",
    "RustMachine.Hooks.constructor", "RustMachine.Hooks.vector", "RustMachine.Hooks.body",
    "RustMachine.Hooks.mul", "RustMachine.Hooks.extMessages", "RustMachine.Hooks.scalar",
    "RustMachine.Hooks.schedule", "RustMachine.Hooks.protocol",
    "RustMachine.bincode_concrete", "RustMachine.bincode_bound", "RustMachine.arbitrary_bincode",
    "RustMachine.bincode_pq128", "RustMachine.arbitrary_bincode_decode",
    "RustMachine.bincode_leaf", "RustMachine.bincode_run", "RustMachine.BincodeAccepts.refines",
    "RustMachine.BincodeAccepts.checked",
    "RustMachine.Messages.component", "RustMachine.Messages.tuple2",
    "RustMachine.Messages.readVector", "RustMachine.Messages.rootPost",
    "RustMachine.Messages.evalPost", "RustMachine.Messages.polyPost",
    "RustMachine.Messages.unitPost", "RustMachine.Messages.claimed", "RustMachine.Messages.same",
    "RustMachine.Messages.parent", "RustMachine.Messages.registry",
    "RustMachine.Messages.deferred", "RustMachine.Messages.serializes",
    "RustMachine.Messages.root", "RustMachine.Messages.switch", "RustMachine.Messages.setup",
    "RustMachine.Messages.gates", "RustMachine.Messages.general",
    "RustMachine.Messages.topic_name", "RustMachine.Messages.emit",
    "RustMachine.Messages.matrix", "RustMachine.Messages.optionIndex",
    "RustMachine.Messages.optionWord", "RustMachine.Messages.layout",
    "RustMachine.Messages.table", "RustMachine.Messages.request", "RustMachine.Messages.affine",
    "RustMachine.Messages.claim", "RustMachine.Messages.backend", "RustMachine.Messages.lifted",
    "RustMachine.Messages.plain",
    "RustMachine.Messages.small_correct", "RustMachine.Messages.index",
    "RustMachine.Messages.word", "RustMachine.Messages.base", "RustMachine.Messages.field",
    "RustMachine.Messages.digest", "RustMachine.Messages.many", "RustMachine.Messages.opt",
    "RustMachine.Messages.pair", "RustMachine.Messages.written", "RustMachine.Messages.fields",
    "RustMachine.Messages.readWord", "RustMachine.Messages.readSize",
    "RustMachine.Messages.readShort", "RustMachine.Messages.readRaw",
    "RustMachine.Messages.readExtension", "RustMachine.Messages.readDigest",
    "RustMachine.Messages.profile_bytes", "RustMachine.Messages.recorded",
    "RustMachine.Binary.four_bytes", "RustMachine.Binary.single_bytes",
    "RustMachine.Binary.single_codec", "RustMachine.Binary.group_codec",
    "RustMachine.Binary.base_codec", "RustMachine.Binary.column_codec",
    "RustMachine.Binary.extension_codec",
    "sexticbytes.collect", "sexticbytes.serialized", "sexticbytes.order", "sexticbytes.entry",
    "sexticbytes.field_order", "sexticbytes.extension",
    "digestbytes.digest_bytes_exact", "digestbytes.digest_codec_exact",
    "digestbytes.image_round_trip", "digestbytes.digest_bytes",
    "RustMachine.PublicCodecs.bincode_valid",
    "RustMachine.parameter_codec",
    "RustMachine.Binary.collect", "RustMachine.Binary.option_bytes",
    "RustMachine.Binary.backend_bytes", "RustMachine.Binary.role_bytes",
    "RustMachine.Binary.specification_bytes", "RustMachine.Binary.descriptor_bytes",
    "RustMachine.Binary.typed_cells", "RustMachine.Binary.field_cells",
    "RustMachine.Binary.whir_bytes", "RustMachine.Binary.lift_bytes",
    "RustMachine.Binary.inner_bytes", "RustMachine.Binary.flag_bytes",
    "RustMachine.Binary.marked_bytes", "RustMachine.Binary.matrix_bytes",
    "RustMachine.Binary.descriptor_codec", "RustMachine.Binary.matrix_codec",
    "RustMachine.Binary.ordinary_codec", "RustMachine.Binary.lifted_codec",
    "RustMachine.Binary.truncation", "RustMachine.Binary.raw_bytes",
    "RustMachine.Binary.number_bytes", "RustMachine.Binary.version_bytes",
    "RustMachine.Binary.long_bytes", "RustMachine.Binary.put_bytes",
    "RustMachine.Binary.string_bytes", "RustMachine.Binary.sequence_bytes",
    "wireint.slice_write", "wireint.flushed", "wireint.stack_bytes", "wireint.heap_bytes",
    "wireint.serializes", "wireint.prepared", "wireint.chunks_correct",
    "HasteBootsExtractedBytes.bitvec_to_le_bytes",
    "wireint.vec_writer_exact", "wireint.vec_writer_records", "wireint.u64_exact",
    "wireint.usize_exact", "wireint.u32_exact", "wireint.u128_exact",
    "RustMachine.basis_ordinals",
    "RustMachine.causal_concrete", "RustMachine.causal_bound", "RustMachine.arbitrary_causal",
    "RustMachine.causal_pq128", "RustMachine.arbitrary_causal_decode",
    "RustMachine.causal_failure", "RustMachine.deterministic_histories",
    "RustMachine.PreparedAccepts.recorded",
    "RustMachine.Interaction.skip", "RustMachine.Interaction.Path.idle",
    "RustMachine.Interaction.Path.after", "RustMachine.Interaction.Path.head",
    "RustMachine.Interaction.Path.same", "RustMachine.Interaction.causal",
    "RustMachine.Interaction.Recorded.path",
    "RustMachine.Interaction.ticks_changed", "RustMachine.Interaction.changed",
    "RustMachine.Interaction.observed", "RustMachine.Interaction.invisible",
    "RustMachine.Interaction.possible", "RustMachine.Interaction.Recorded.executed",
    "RustMachine.Interaction.Recorded.replay", "RustMachine.Interaction.Recorded.returns",
    "RustMachine.adaptive_failure", "RustMachine.adaptive_concrete",
    "RustMachine.adaptive_bound", "RustMachine.arbitrary_adaptive", "RustMachine.adaptive_pq128",
    "RustMachine.arbitrary_adaptive_decode",
    "RustMachine.only_main", "RustMachine.no_key", "RustMachine.RoleSpan.no_fields",
    "RustMachine.Transcribed.clear_header", "RustMachine.Transcribed.header_tag",
    "RustMachine.ExecutionAt.header_tags", "RustMachine.AcceptedSource.guard",
    "RustMachine.any_size_concrete", "RustMachine.any_size_bound",
    "RustMachine.arbitrary_any_size", "RustMachine.any_size_pq128",
    "RustMachine.arbitrary_any_size_decode",
    "RustMachine.stopped_failure", "RustMachine.returned_concrete", "RustMachine.returned_bound",
    "RustMachine.arbitrary_returned", "RustMachine.returned_pq128",
    "RustMachine.arbitrary_returned_decode",
    "RustMachine.prepared_failure", "RustMachine.prepared_concrete",
    "RustMachine.prepared_bound", "RustMachine.arbitrary_prepared", "RustMachine.prepared_pq128",
    "RustMachine.arbitrary_prepared_decode",
    "RustMachine.gate_window", "RustMachine.counted_argument", "RustMachine.selected_count",
    "RustMachine.PreparedAccepts.check", "RustMachine.PreparedAccepts.checked",
    "RustKernels.reference_inj", "RustKernels.gatePair_inj", "RustKernels.wireProgram_inj",
    "RustKernels.wireProgram_length",
    "RustMachine.key_failure", "RustMachine.key_concrete", "RustMachine.key_bound",
    "RustMachine.arbitrary_key", "RustMachine.key_pq128", "RustMachine.arbitrary_key_decode",
    "RustMachine.AcceptedKey.typed", "RustMachine.AcceptedKey.checked",
    "RustMachine.Rates.accepted", "RustMachine.KeyData.Sized.provision",
    "RustMachine.preprocess_valid", "RustMachine.preprocess_exact",
    "RustMachine.KeyData.row_size", "RustMachine.KeyData.Dimensions.present",
    "RustMachine.KeyData.element", "RustMachine.KeyData.read_eq",
    "RustMachine.KeyData.read_cell", "RustMachine.KeyData.switch_read",
    "RustMachine.KeyData.rotation_read", "RustMachine.KeyData.Sized.switch",
    "RustMachine.KeyData.Sized.rotate",
    "RustMachine.KeyData.gadget_checked", "RustMachine.KeyData.dimensions",
    "RustMachine.Rates.four", "RustMachine.Rates.absent", "RustMachine.Rates.role_checked",
    "RustMachine.Rates.family_eq", "RustMachine.Rates.descriptor_checked",
    "RustMachine.Rates.selected", "RustMachine.Rates.identifies",
    "RustMachine.Rates.string_bytes", "RustMachine.Rates.prime_eq",
    "RustMachine.Rates.logical_vars", "RustMachine.Rates.sparse_eq", "RustMachine.Rates.forbid",
    "RustMachine.Rates.demand", "RustMachine.Rates.truth", "RustMachine.Rates.matched",
    "RustMachine.Rates.checked_matrix",
    "RustMachine.Rates.dimensions", "RustMachine.Rates.layout",
    "RustMachine.Rates.verified_schedule",
    "RustMachine.Rates.round_step", "RustMachine.Rates.rounds",
    "RustMachine.Rates.reduced", "RustMachine.Rates.roots", "RustMachine.Rates.domain",
    "RustMachine.Rates.scale", "RustMachine.Rates.choice_of_rate",
    "RustMachine.Rates.rate_known",
    "RustMachine.Rates.coefficients", "RustMachine.Rates.coefficient_at",
    "RustMachine.Rates.canonical", "RustMachine.Rates.basis_map",
    "RustMachine.Rates.narrow_table", "RustMachine.Rates.profile_table",
    "RustMachine.typed_failure", "RustMachine.typed_concrete", "RustMachine.typed_bound",
    "RustMachine.arbitrary_rust", "RustMachine.typed_pq128", "RustMachine.arbitrary_decode",
    "RustMachine.AcceptedRust.blocks", "RustMachine.AcceptedRust.checked",
    "RustMachine.AcceptedRust.result",
    "RustMachine.Typed.read_accumulators", "RustMachine.Typed.evaluation",
    "RustMachine.Typed.correct",
    "RustMachine.Typed.columns", "RustMachine.Typed.header", "RustMachine.Typed.length",
    "RustMachine.Typed.read_row", "RustMachine.Typed.row_words",
    "RustMachine.Typed.prefix_count", "RustMachine.Typed.batch_count",
    "RustMachine.Typed.announced_count", "RustMachine.Typed.actual_header",
    "RustMachine.Typed.digest_bytes", "RustMachine.Typed.sextic_words",
    "RustMachine.Typed.projected", "RustMachine.Typed.same",
    "RustMachine.blocks_failure", "RustMachine.blocks_concrete", "RustMachine.blocks_bound",
    "RustMachine.arbitrary_from_blocks", "RustMachine.blocks_pq128",
    "RustMachine.AcceptedBlocks.tables", "RustMachine.AcceptedBlocks.checked",
    "RustMachine.tables_failure", "RustMachine.tables_concrete", "RustMachine.tables_bound",
    "RustMachine.arbitrary_from_tables", "RustMachine.tables_pq128",
    "RustMachine.reify_roots", "RustMachine.reify_verifier", "RustMachine.ComputedSetup.exact",
    "RustMachine.AcceptedTables.from_key", "RustMachine.AcceptedTables.checked",
    "RustMachine.setup_reset", "RustMachine.profile_received", "RustMachine.setup_role",
    "RustMachine.matrix_received", "RustMachine.inner_received", "RustMachine.lift_received",
    "RustMachine.setup_requests", "RustMachine.FromTables.rebuilt",
    "fixed.channel_source", "fixed.channel_matrix_source", "fixed.channel_descriptor_source",
    "transforms.rebuilt", "transforms.Rebuilt.count",
    "transforms.expansion_ok", "transforms.Sent.reply",
    "transforms.pair",
    "transforms.group_call",
    "transforms.slots_at", "transforms.slot_limit", "transforms.slots_call",
    "transforms.branch_order", "transforms.subtree_call", "transforms.tree_call",
    "transforms.leaf_words", "transforms.base_encoding", "transforms.leaf_call",
    "transforms.stamp_data", "transforms.called", "transforms.extend", "transforms.push_byte",
    "transforms.empty", "transforms.canonical", "transforms.cast32", "transforms.cast8",
    "transforms.parent_call", "transforms.binding_call",
    "transforms.columns_loop", "transforms.encoded_columns",
    "transforms.quotient", "transforms.remainder", "transforms.read_row_loop",
    "transforms.read_row",
    "transforms.rotation_at", "transforms.switching_at",
    "transforms.padding", "transforms.encoded", "transforms.codeword",
    "transforms.squared_root", "transforms.append_value", "transforms.root_loop",
    "transforms.power_table",
    "transforms.Powers.squared", "transforms.splice_step", "transforms.butterfly_loop",
    "transforms.transform_verified",
    "transforms.next_step", "transforms.subtract_loop", "transforms.coefficients_verified",
    "transforms.read_word", "transforms.change_word", "transforms.half_size", "transforms.aside",
    "transforms.combine",
    "RustMachine.source_concrete",
    "RustMachine.source_bound", "RustMachine.arbitrary_accepted", "RustMachine.source_pq128",
    "RustMachine.SourceResult.alternative", "RustMachine.Ends.idles",
    "RustMachine.SourceResult.covered",
    "RustMachine.PostedClaim.success", "RustMachine.SourceCorrect.valid",
    "RustMachine.SourceCorrect.uniqueTrace", "RustMachine.SubmittedClaim.samePublic",
    "RustMachine.SourceCorrect.public", "RustMachine.SourceCorrect.wired",
    "RustMachine.Grounded.posted", "RustMachine.PostedClaim.sameAccumulator",
    "RustMachine.SubmittedClaim.unique", "RustMachine.PostedClaim.unique",
    "RustMachine.AcceptedSource.checked", "RustMachine.compiled_source",
    "RustMachine.Transcribed.accepted_pages", "RustMachine.CheckedParts.inspection",
    "RustMachine.Includes.materials", "RustMachine.ProfileIo.read", "RustMachine.profile_slot",
    "RustMachine.profile_in_book", "RustMachine.CompleteRun.identifier",
    "fixed.suite_is_shake", "fixed.descriptor_source",
    "RustMachine.ParameterQueries.matrix", "RustMachine.ParameterQueries.plain",
    "RustMachine.ParameterQueries.lift", "RustMachine.Selected.parameters",
    "RustMachine.CompleteRun.profile_log", "RustMachine.Selected.pair_hashes",
    "RustMachine.Selected.role", "RustMachine.Selected.main", "RustMachine.Selected.key",
    "RustMachine.concrete_packed", "RustMachine.Selected.virtual", "RustMachine.Selected.listed",
    "RustMachine.CompleteRun.matrix_parameters", "RustMachine.CompleteRun.images",
    "RustMachine.detailed_steps", "RustMachine.detailed_run", "RustMachine.parameter_visit",
    "RustMachine.Detailed.manifest",
    "RustMachine.remaining_steps", "RustMachine.dispatch_digest", "RustMachine.WhirAt.contexts",
    "RustMachine.framed_run", "RustMachine.FrameRun.callback", "RustMachine.fx_steps",
    "RustMachine.ParameterIo.reset", "RustMachine.digest_reset", "RustMachine.digest_slot",
    "RustMachine.digest_return", "RustMachine.reset_book", "RustMachine.digest_book",
    "RustMachine.context_book",
    "fixed.matrix_source",
    "RustMachine.constructor_tokens", "RustMachine.Start.initial_view", "RustMachine.first_view",
    "RustMachine.header_bytes", "RustMachine.CompleteRun.initial_frames",
    "RustMachine.CompleteRun.profile_pages",
    "RustMachine.Descriptor.bytes", "RustMachine.profile_message",
    "RustMachine.base_leaf", "RustMachine.id_same", "RustMachine.prior_same",
    "RustMachine.adapted_same", "RustMachine.fetched_profile",
    "RustMachine.Transcribed.main_pages", "RustMachine.Transcribed.key_pages",
    "RustMachine.rotation_rows", "RustMachine.Transcribed.public_pages",
    "RustMachine.late_context", "RustMachine.Transcribed.main_log",
    "RustMachine.Transcribed.key_log",
    "RustMachine.past_length", "RustMachine.RootData.trailer", "RustMachine.Framed.rotation",
    "RustMachine.Framed.switching",
    "RustMachine.header_topic", "RustMachine.first_header", "RustMachine.initial_slot",
    "RustMachine.main_previous", "RustMachine.Transcribed.main_slot",
    "RustMachine.Transcribed.key_slot", "RustMachine.borrow_slot",
    "RustMachine.Transcribed.framed",
    "RustMachine.RootData.coefficient_bytes", "RustMachine.Grounded.input_bytes",
    "RustMachine.Grounded.acc_bytes", "RustMachine.Grounded.main_bytes",
    "RustMachine.Grounded.mask_bytes", "RustMachine.Grounded.body_bytes",
    "RustMachine.HeadersAt.switch_names", "RustMachine.Grounded.switch_bytes",
    "RustMachine.empty_tuple", "RustMachine.RootData.encoded",
    "RustMachine.RootData.borrow_bytes", "RustMachine.start_bytes",
    "RustMachine.RootData.delay_bytes", "RustMachine.Includes.publicInputs",
    "RustMachine.Grounded.validated", "RustMachine.Grounded.repeated",
    "RustMachine.Grounded.recorded", "RustMachine.HeadersAt.filed",
    "RustMachine.switch_bytes", "RustMachine.inner_bytes", "RustMachine.main_output",
    "RustMachine.switch_output", "RustMachine.version_code", "RustMachine.main_number",
    "RustMachine.key_number",
    "RustMachine.PublicImages.roles", "RustMachine.CompleteRun.headers",
    "RustMachine.per_column", "RustMachine.nonempty_vec", "RustMachine.fetch_words",
    "RustMachine.EndpointWords.acc_bytes", "RustMachine.EndpointWords.mask_bytes",
    "RustMachine.Detailed.endpoint_lengths", "RustMachine.EndpointWords.output",
    "RustMachine.Invoked.key_length", "RustMachine.Grounded.received_columns",
    "RustMachine.Grounded.output", "RustMachine.Grounded.endpoint_columns",
    "RustMachine.PublicPair.size", "RustMachine.PublicPrefix.size",
    "RustMachine.Detailed.gate_width", "RustMachine.Detailed.submission",
    "RustMachine.EndAt.input_origin", "RustMachine.Spelled.gate_width",
    "RustMachine.list_fixed", "RustMachine.array_fixed", "RustMachine.root_bytes",
    "RustMachine.context_bytes", "RustMachine.get_words", "RustMachine.wire_mask",
    "RustMachine.cipher_bytes", "RustMachine.column_ext", "RustMachine.columns_value",
    "RustMachine.wire_len", "RustMachine.GivenGate.encoding",
    "RustMachine.RootData.borrowed", "RustMachine.RootData.late", "RustMachine.MainData.listed",
    "RustMachine.KeyData.listed", "RustMachine.InRange.mode_eq", "RustMachine.MainData.layout",
    "RustMachine.KeyData.layout",
    "RustMachine.Invoked.direct_counts", "RustMachine.direct_input", "RustMachine.direct_order",
    "RustMachine.DirectListed.filed", "RustMachine.MatchedRegion.filed",
    "RustMachine.fixed_rows", "RustMachine.at_gates", "RustMachine.inputs_count",
    "RustMachine.batch_inputs", "RustMachine.batch_middle", "RustMachine.role_size",
    "RustMachine.all_lengths", "RustMachine.width_at", "RustMachine.BatchListed.carries",
    "RustMachine.listed_key", "RustMachine.BatchListed.filed",
    "RustMachine.material_bind", "RustMachine.material_head", "RustMachine.Detailed.key_head",
    "RustMachine.Includes.assembly", "RustMachine.Transcribed.fixed",
    "RustMachine.RoleRun.recorded",
    "RustMachine.Includes.prefix", "RustMachine.Includes.material", "RustMachine.keyOracle_inj",
    "RustMachine.Detailed.key_roots", "RustMachine.parameter_call",
    "RustMachine.Detailed.main_contexts", "RustMachine.Detailed.batch_contexts",
    "tuples.parameter_loop", "tuples.parameter_list",
    "support.collected_batch", "support.columns_list",
    "RustMachine.Region.described", "RustMachine.u32s", "RustMachine.Region.joined",
    "RustMachine.MatchedRegion.plan_cap", "RustMachine.Invoked.direct_columns",
    "RustMachine.plan_equality", "RustMachine.plan_receipt",
    "RustMachine.MatchedRegion.resolved", "RustMachine.FullSchedule.resolved",
    "RustMachine.direct_code", "RustMachine.RoleSpan.authenticated", "RustMachine.table_main",
    "RustMachine.table_key", "RustMachine.position_digest", "RustMachine.lookup_source",
    "RustMachine.RoleSpan.main_matches", "RustMachine.RoleSpan.key_matches",
    "RustMachine.Registration.positions", "RustMachine.Link.fork_parent",
    "RustMachine.lookup_parent", "RustMachine.RoleSpan.registry_position",
    "RustMachine.covers_questions", "RustMachine.RoleSpan.catalog",
    "RustMachine.RoleSpan.catalog_time",
    "RustMachine.context_transport",
    "RustMachine.RoleSpan.unopened", "RustMachine.RoleSpan.order_before",
    "RustMachine.opening_at_index", "RustMachine.RoleSpan.checked",
    "RustMachine.Transcribed.checked",
    "RustMachine.RoleSpan.order_after", "RustMachine.Transcribed.ordered",
    "RustMachine.Spelled.main_answers", "RustMachine.Spelled.key_answers",
    "RustMachine.RoleSpan.preliminary", "RustMachine.FirstChecks.finish",
    "RustMachine.TerminalRead.guarded", "RustMachine.RoleSpan.guards",
    "RustMachine.FusedRows.answers", "RustMachine.EndRows.answers",
    "RustMachine.MatchedRegion.key_answers",
    "RustMachine.BatchBuilt.first_checks", "RustMachine.MatchedRegion.first_solo",
    "RustMachine.MatchedRegion.first_many",
    "RustMachine.FramesAt.at_message", "RustMachine.gate_letters", "RustMachine.letters_nil",
    "RustMachine.FramesAt.main_values", "RustMachine.FramesAt.key_values",
    "RustMachine.Transcribed.main_messages", "RustMachine.Transcribed.key_messages",
    "RustMachine.word_row", "RustMachine.word_rows", "RustMachine.word_group",
    "RustMachine.word_groups", "RustMachine.cmux_bytes", "RustMachine.monomial_bytes",
    "RustMachine.prefix_bytes", "RustMachine.product_bytes",
    "RustMachine.PrefixAt.sizes", "RustMachine.StageAt.prefix_digits",
    "RustMachine.MatchedRegion.prefix_built", "RustMachine.MatchedRegion.prefix_answers",
    "RustMachine.GateRow.submitted", "RustMachine.FusedRowsAt.cmux_answers",
    "RustMachine.FusedRowsAt.mono_answers",
    "curves.cyclic_receipt", "curves.rows_copied", "curves.monomial_receipt",
    "RustMachine.StageAt.individual", "RustMachine.InputAt.answers",
    "RustMachine.BatchBuilt.input_arrays", "RustMachine.BatchBuilt.input_answers",
    "RustMachine.MatchedRegion.input_answers",
    "RustMachine.SoloBuilt.lookup_answers", "RustMachine.Printed.stacked",
    "RustMachine.BatchBuilt.lookup_answers",
    "RustMachine.vector_all", "RustMachine.groups_at", "RustMachine.StageAt.column_length",
    "RustMachine.BatchBuilt.product_answers", "RustMachine.packed_cell",
    "RustMachine.single_cells", "RustMachine.factor_response",
    "RustMachine.SoloBuilt.product_answers",
    "support.rectangle",
    "curves.inputs_length",
    "RustMachine.copied_unique", "RustMachine.copied_matrix_unique",
    "RustMachine.copied_query_unique", "RustMachine.ProductStages.shared",
    "RustMachine.rows_all", "RustMachine.StageAt.answers",
    "RustMachine.StageAt.cell",
    "RustMachine.RoleSpan.printed", "RustMachine.phase_take", "RustMachine.RoleSpan.projected",
    "RustMachine.MatchedRegion.finish_receipt",
    "RustMachine.Steps.extends_frames", "RustMachine.Steps.page_header",
    "RustMachine.Steps.page_finish",
    "RustMachine.Cuts.transcribed",
    "RustMachine.RoleSpan.end_log", "RustMachine.RoleSpan.at_pcs",
    "RustMachine.RoleSpan.all_draws", "RustMachine.RoleSpan.frames",
    "RustMachine.RoleSpan.header", "RustMachine.RoleSpan.roots",
    "RustMachine.RoleSpan.final_frames", "RustMachine.RoleSpan.before_claim",
    "RustMachine.RoleSpan.backends", "RustMachine.RoleSpan.initial_backends",
    "RustMachine.RoleSpan.local_page",
    "RustMachine.HasLetters.extend", "RustMachine.Invoked.first_letters",
    "RustMachine.RoleRun.written", "RustMachine.WrittenRole.opening",
    "RustMachine.emitted_one", "RustMachine.request_here", "RustMachine.Steps.filtered_prefix",
    "RustMachine.Steps.request", "RustMachine.Steps.fields", "RustMachine.Steps.between",
    "RustMachine.Between.fixed", "RustMachine.Between.recorded",
    "RustMachine.Quiet.unwritten", "RustMachine.gate_writes", "RustMachine.gate_series",
    "RustMachine.rotation_writes", "RustMachine.one_gate_writes",
    "RustMachine.prefix_end_writes", "RustMachine.RoleRun.late", "RustMachine.RoleRun.pcs_keeps",
    "RustMachine.direct_lookup_write", "RustMachine.batch_lookup_write",
    "RustMachine.RoleRun.lookup_write", "RustMachine.LookupWrite.location",
    "RustMachine.LookupWrite.added", "RustMachine.LookupWrite.roots",
    "RustMachine.LookupWrite.record",
    "RustMachine.no_digest_child", "RustMachine.no_child_event", "RustMachine.no_child_trace",
    "RustMachine.unmoved_chain", "RustMachine.posted_child",
    "RustMachine.direct_writes", "RustMachine.individual_writes",
    "RustMachine.batch_head_writes", "RustMachine.prefix_head_writes",
    "RustMachine.many_key_writes", "RustMachine.RoleRun.early",
    "RustMachine.cmux_writes", "RustMachine.fused_writes", "RustMachine.prefix_writes",
    "RustMachine.factor_writes", "RustMachine.hadamard_writes", "RustMachine.bind_writes",
    "RustMachine.topic_of", "RustMachine.topic_inj", "RustMachine.parent_message",
    "RustMachine.letters_append", "RustMachine.letters_cons", "RustMachine.Unwritten.writes",
    "RustMachine.Writes.trans", "RustMachine.Writes.left", "RustMachine.Writes.right",
    "RustMachine.Posted.writes", "RustMachine.write_child",
    "RustMachine.no_main_write", "RustMachine.no_digest_write", "RustMachine.no_write",
    "RustMachine.Unwritten.rfl", "RustMachine.Unwritten.trans", "RustMachine.unwritten_leaf",
    "RustMachine.unwritten_chain", "RustMachine.unwritten_child", "RustMachine.unwritten_call",
    "RustMachine.read_main", "RustMachine.PacketPair.key_readings", "RustMachine.prefix_mode",
    "RustMachine.PublicPages.decoded", "RustMachine.ExecutionAt.decoded",
    "RustMachine.WithFrontend.both", "RustMachine.source_both", "RustMachine.compiled_both",
    "RustMachine.PrefixBound.single_printed", "RustMachine.PrefixBound.batch_printed",
    "RustMachine.Spelled.prefix_check",
    "RustMachine.MainMiddle.one_prefix", "RustMachine.MainMiddle.many_prefix",
    "RustMachine.single_prefix_path", "RustMachine.PrefixBound.single",
    "RustMachine.many_prefix_path", "RustMachine.PrefixBound.batched",
    "RustMachine.PrefixBound.common", "RustMachine.split_gate", "RustMachine.split_end",
    "RustMachine.PrefixBound.linked", "RustMachine.PrefixBound.checked",
    "RustMachine.MatchedRegion.prefix_stage", "RustMachine.IssuedPrefix.paid",
    "RustMachine.indexed_gate", "RustMachine.indexed_answer", "RustMachine.row_lanes",
    "RustMachine.StageAt.prior", "RustMachine.StageAt.group_digits",
    "RustMachine.StageAt.end_rows",
    "RustMachine.PrefixResult.staged",
    "RustMachine.PrefixRow.result", "RustMachine.wire_shape_inj", "RustMachine.edge_parts",
    "RustMachine.PrefixResult.finish",
    "RustMachine.PrefixFields.shift", "RustMachine.CountedPrefix.sizes",
    "RustMachine.initial_plan", "RustMachine.PrefixChecks.evaluated",
    "RustMachine.Includes.prefixFront", "RustMachine.Detailed.prefix_count",
    "RustMachine.Detailed.prepared_prefix", "RustMachine.array_read",
    "RustMachine.vector_nonempty", "RustMachine.PreparedPrefix.accepted_front",
    "RustMachine.PreparedPrefix.accepted_finish",
    "RustMachine.PrefixFields.unique", "RustMachine.Includes.fusion",
    "RustMachine.Includes.prefixOps",
    "RustMachine.skip_spectrum", "RustMachine.at_address", "RustMachine.native_spectrum",
    "support.prefix_created",
    "support.paired_fill", "support.digit_entries", "support.digit_claim",
    "curves.final_loop", "curves.answers_verified",
    "curves.final_folded", "curves.written_diff", "curves.difference_halves", "curves.final_row",
    "curves.factor_cell", "curves.prefix_evaluated",
    "curves.no_gate_variables", "curves.gate_fold", "curves.gate_slices",
    "curves.width_power", "curves.concatenate_rows", "curves.zero_pad", "curves.padded_rows",
    "curves.group_loop", "curves.terms",
    "curves.group_read", "curves.cell_map", "curves.prefix_gate", "curves.TermRows.extend",
    "curves.checked_width", "curves.checked_row", "curves.checked_cells", "curves.group_shape",
    "curves.add_prior_lane", "curves.add_prior",
    "curves.evaluate_repeated", "curves.evaluate_part", "curves.initial_evaluated",
    "curves.transformed_word", "curves.start_spectra",
    "curves.binary_sizes", "curves.greater_points", "curves.total_parts", "curves.total_point",
    "curves.cloned_extension", "curves.Related.dropped", "curves.Related.joined",
    "curves.from_query", "curves.gt_loop",
    "curves.pair_sum_cells", "curves.pair_sum",
    "RustMachine.BothParts.received", "RustMachine.WithFrontend.fused",
    "RustMachine.source_fused", "RustMachine.compiled_fused",
    "RustMachine.FusedRows.single_seen", "RustMachine.FusedBound.single_printed",
    "RustMachine.FusedBound.batch_printed", "RustMachine.Views.rotation_part",
    "RustMachine.Spelled.fused_check",
    "RustMachine.MainMiddle.one_fused", "RustMachine.MainMiddle.many_fused",
    "RustMachine.single_fused_path", "RustMachine.FusedBound.single",
    "RustMachine.many_fused_path", "RustMachine.FusedBound.batched",
    "RustMachine.MainBound.funded", "RustMachine.MainBound.simple",
    "RustMachine.Completed.products", "RustMachine.MainBound.trials",
    "RustMachine.FusedBound.common", "RustMachine.FusedBound.one_checked",
    "RustMachine.FusedBound.gates_checked",
    "RustMachine.Settlement.mono_link",
    "RustMachine.GateInputs.monomial", "RustMachine.Includes.accumulate",
    "RustMachine.Includes.monomial", "RustMachine.verified_root",
    "RustMachine.FusedCall.checked",
    "RustMachine.StageAt.submitted_rows", "RustMachine.StageAt.digits",
    "RustMachine.FusedRowsAt.monomial",
    "curves.one_query", "curves.single_rows", "curves.fused_verified",
    "curves.column_value", "curves.changed_lane", "curves.add_digit_lane",
    "curves.digit_reconstruction",
    "curves.half_update", "curves.half_queries",
    "curves.Related.suffix", "curves.round_part", "curves.half_part", "curves.public_evaluated",
    "curves.row_step", "curves.all_rows", "curves.monomial_rows",
    "curves.zero_row", "curves.active_row", "curves.extend_raw", "curves.MatrixPrefix.zero",
    "curves.MatrixPrefix.stored", "curves.MatrixPrefix.extend",
    "curves.phase_loop", "curves.mono_one_loop", "curves.filled_raw", "curves.phase_one",
    "curves.phase_evaluated",
    "curves.build_row", "curves.phase_base", "curves.phase_mix", "curves.phase_subtract",
    "curves.us_bit", "curves.monomial_step", "curves.monomial_power", "curves.usize_times",
    "curves.exponent_walk", "curves.lane_bits", "curves.monomial_exponent",
    "RustMachine.PublicRotation.prepared", "RustMachine.fused_shape",
    "RustMachine.Settlement.cyclic_link",
    "RustMachine.MatchedRegion.fused_rows", "RustMachine.fused_request",
    "RustMachine.MatchedRegion.fused_stage", "RustMachine.Settlement.served",
    "RustMachine.FusedRowsAt.cyclic",
    "RustMachine.raw_value_eq", "RustMachine.cmx_sent", "RustMachine.StageAt.responses",
    "RustMachine.Includes.gates", "RustMachine.Includes.cyclic", "RustMachine.wire_ends_inj",
    "RustMachine.RotationSize.cyclic", "RustMachine.Accumulation.checked",
    "curves.public_halves", "curves.single_answers", "curves.list_rows",
    "curves.accepted_cyclic",
    "curves.cyclic_checked",
    "curves.lane_read", "curves.lane_pass", "curves.all_lanes",
    "curves.rawRow_words", "curves.row_value", "curves.same_word", "curves.width_values",
    "curves.sum_rows_loop", "curves.sum_rows",
    "curves.Related.prefix", "curves.coefficient_part", "curves.split_words",
    "curves.coefficients_at", "curves.weighted_at",
    "curves.Filled.points", "curves.state_queries", "curves.state_length",
    "curves.wrap_words", "curves.shifted_words", "curves.shifted_queries",
    "curves.carry_head", "curves.carry_loop",
    "curves.clear_loop", "curves.clear_result", "curves.Filled.push", "curves.zero_bits",
    "curves.row_weight_loop", "curves.row_weight_at",
    "curves.select_loop", "curves.select_checked",
    "curves.pair_at", "curves.pair_written", "curves.pair_updated", "curves.low_bit",
    "curves.shift_value",
    "curves.Widths.exact", "curves.Widths.rows", "curves.Widths.coefficients",
    "curves.select_result", "curves.clone_vec", "curves.clone_base", "curves.clone_matrix",
    "curves.clone_pair", "curves.pair_copy",
    "curves.dot_column_loop", "curves.dot_column", "curves.vector_column",
    "curves.product_vector", "curves.product_matrix", "curves.pair_result",
    "curves.Written.words", "curves.diagonal_loop", "curves.diagonal", "curves.identity_matrix",
    "curves.zero_matrix",
    "RustMachine.Rotations.origin", "RustMachine.LastChecks.origin",
    "RustMachine.Assigned.frontend", "RustMachine.source_frontend",
    "RustMachine.compiled_frontend",
    "RustMachine.GivenGate.fused_input", "RustMachine.GivenGate.prefix_input",
    "RustMachine.Detailed.normalized", "RustMachine.RotationArguments.origin",
    "RustMachine.Detailed.public_front", "RustMachine.Grounded.frontend",
    "RustMachine.Includes.transfers", "RustMachine.Includes.frontend",
    "RustMachine.Detailed.rotation_size",
    "RustMachine.radix_size", "RustMachine.actual_shape", "RustMachine.half_usize",
    "RustMachine.odd_usize", "RustMachine.base_step", "RustMachine.base_word",
    "RustMachine.wire_scalar_inj", "RustMachine.wire_statement_inj",
    "RustMachine.wire_general_inj", "RustMachine.wire_plan_inj", "RustMachine.config_inj",
    "RustMachine.PublicPair.front", "RustMachine.PublicPrefix.front",
    "RustMachine.prefix_loop", "RustMachine.prefix_plans",
    "RustMachine.frontend_from_inputs", "RustMachine.general_frontend",
    "RustMachine.fused_frontend",
    "RustMachine.acc_step", "RustMachine.acc_choice", "RustMachine.fill_acc",
    "RustMachine.public_acc",
    "RustMachine.gather_unique", "RustMachine.gather_eq", "RustMachine.acc_zero",
    "RustMachine.diff_word", "RustMachine.diff_mod", "RustMachine.diff_correct",
    "RustMachine.reduced_difference", "RustMachine.gold_sub", "RustMachine.usize_rem",
    "RustMachine.usize_sum", "RustMachine.acc_signed",
    "RustMachine.mask_loop", "RustMachine.mask_plan",
    "RustMachine.rounded_word", "RustMachine.switched_word", "RustMachine.capacity_step",
    "RustMachine.capacity",
    "RustMachine.Rotated.earlier", "RustMachine.Rotated.start",
    "RustMachine.Mapped.assigned", "RustMachine.source_assigned",
    "RustMachine.compiled_assigned",
    "RustMachine.KeyRows.single_seen", "RustMachine.SwitchBound.single_printed",
    "RustMachine.SwitchBound.batch_printed", "RustMachine.Views.switch_part",
    "RustMachine.Spelled.grounded", "RustMachine.Grounded.accumulator",
    "RustMachine.GivenGate.columns", "RustMachine.row_index", "RustMachine.from_inputs",
    "RustMachine.extraction_lengths", "RustMachine.Detailed.endpoint_copies",
    "RustMachine.KeyRow.endpoint_words", "RustMachine.Spelled.endpoint_words",
    "RustMachine.EndpointWords.read", "RustMachine.EndpointWords.handoff_words",
    "RustMachine.Detailed.hand_columns", "RustMachine.CompleteRun.handoff",
    "RustMachine.Includes.endpoints", "RustMachine.Includes.handoff",
    "RustMachine.ComputeStatement.actual", "RustMachine.BorrowStatement.actual",
    "RustMachine.normalized_mapper", "RustMachine.NormalizeStatements.actual",
    "RustMachine.NormalizeStatements.count", "RustMachine.SendColumns.actual",
    "RustMachine.SendGeneral.actual",
    "RustMachine.columns_exact", "RustMachine.batch_columns", "RustMachine.prefix_columns",
    "RustMachine.wire_copy", "RustMachine.wire_clone", "RustMachine.normalized_statement",
    "RustMachine.normalized_general", "RustMachine.collected_inputs",
    "RustMachine.batch_preserved", "RustMachine.prefix_preserved",
    "RustMachine.KeyMiddle.solo_sizes", "RustMachine.KeyMiddle.batch_sizes",
    "RustMachine.SwitchBound.single", "RustMachine.SwitchBound.batched",
    "RustMachine.MatchedRegion.switch_bound", "RustMachine.completed_both",
    "RustMachine.SwitchBound.solo_inputs", "RustMachine.SwitchBound.batch_inputs",
    "RustMachine.SwitchBound.solo_output", "RustMachine.SwitchBound.batch_output",
    "RustMachine.IssuedInput.paid", "RustMachine.IssuedExtraction.paid",
    "RustMachine.Settlement.input_link", "RustMachine.Settlement.extract_link",
    "RustMachine.KeyRow.evaluations", "RustMachine.MatchedRegion.issued_extraction",
    "RustMachine.prepare_input", "RustMachine.Detailed.endpoint_at",
    "RustMachine.Detailed.radix_at", "RustMachine.endpoint_cell",
    "RustMachine.MatchedRegion.issued_input",
    "RustMachine.publicTable_inj", "RustMachine.IssuedBias.value",
    "RustMachine.Includes.grouped", "RustMachine.Includes.endpoint",
    "RustMachine.Invoked.input_role", "RustMachine.endpoint_dimensions",
    "curves.extracted_rows",
    "curves.extract_coordinate", "curves.mask_loop", "curves.extraction_table",
    "curves.prepared", "curves.BatchAt.add", "curves.prepared_batch",
    "curves.word_get", "curves.stored_halves", "curves.input_loop", "curves.input_table",
    "curves.equal_words", "curves.known_equation", "curves.every_input",
    "curves.switch_radix", "curves.reconstructed_lane", "curves.reconstruction_result",
    "curves.evaluate_steps", "curves.word_copy", "curves.evaluated",
    "curves.Stored.apply_pair", "curves.Stored.last",
    "curves.counted_loop", "curves.Written.empty", "curves.Written.append",
    "curves.layer_values",
    "curves.lane_loop", "curves.lane_result",
    "RustMachine.key_block", "RustMachine.end_block", "RustMachine.InputAt.provided",
    "RustMachine.ExtractionAt.provided",
    "RustMachine.BatchBuilt.lead", "RustMachine.BatchBuilt.endRow",
    "RustMachine.MatchedRegion.input_batch", "RustMachine.MatchedRegion.end_batch",
    "RustMachine.MatchedRegion.switch_rows",
    "RustMachine.CopiedValue.issued", "RustMachine.Includes.auth", "RustMachine.Includes.groups",
    "RustMachine.MemberAt.read", "RustMachine.MemberAt.element", "RustMachine.value_at",
    "RustMachine.Groups_at",
    "support.query_copy", "support.rotation_groups",
    "support.stage_groups", "support.known_groups", "support.end_groups",
    "RustMachine.Settlement.simple_link", "RustMachine.Settlement.trials_link",
    "RustMachine.Settlement.simple_test", "RustMachine.Settlement.trials_test",
    "RustMachine.Settlement.funded_main", "RustMachine.Settlement.funded_key",
    "RustMachine.Settlement.provided", "RustMachine.settle_at",
    "RustMachine.MatchedRegion.settled", "RustMachine.Cuts.settled",
    "RustMachine.issued_at", "RustMachine.single_point", "RustMachine.single_value",
    "RustMachine.simple_sample", "RustMachine.direct_slot", "RustMachine.at_factor",
    "RustMachine.SoloBuilt.products", "RustMachine.SoloBuilt.provided",
    "RustMachine.single_issued", "RustMachine.trial_issued", "RustMachine.BatchBuilt.data_eq",
    "RustMachine.BatchBuilt.products", "RustMachine.shared_slot",
    "RustMachine.BatchBuilt.provided", "RustMachine.MatchedRegion.one_provided",
    "RustMachine.MatchedRegion.many_provided",
    "RustMachine.coef_at", "RustMachine.public_at", "RustMachine.coef_request",
    "RustMachine.public_request", "RustMachine.MatchedRegion.stage_spec",
    "RustMachine.StageAt.answer_at", "RustMachine.StageAt.responded",
    "RustMachine.MatchedRegion.built_products", "RustMachine.ProductStages.provided_left",
    "RustMachine.ProductStages.provided_right",
    "RustMachine.same_pairs", "RustMachine.encoded_element", "RustMachine.packed_pair_at",
    "RustMachine.matched_point", "RustMachine.issued_point", "RustMachine.copied_point",
    "RustMachine.StageAt.index_eq", "RustMachine.StageAt.point_eq", "RustMachine.StageAt.lanes",
    "RustMachine.Issue.result",
    "support.single_return",
    "RustMachine.Scripts.mapped", "RustMachine.source_mapped", "RustMachine.compiled_mapped",
    "RustMachine.table_limit", "RustMachine.PacketPair.sizes", "RustMachine.Cuts.views",
    "RustMachine.MatchedRegion.projected", "RustMachine.MatchedRegion.guarded",
    "RustMachine.Spelled.early_lengths", "RustMachine.guard_cast", "RustMachine.Cuts.guards",
    "RustMachine.solo_cell", "RustMachine.solo_posted", "RustMachine.field_row",
    "RustMachine.selected_row", "RustMachine.SoloBuilt.projection",
    "RustMachine.root_positions", "RustMachine.DirectListed.positions",
    "RustMachine.DirectListed.representative", "RustMachine.same_table",
    "RustMachine.table_injective", "RustMachine.SoloBuilt.produced",
    "RustMachine.Includes.builder", "RustMachine.Includes.roots",
    "RustMachine.MatchedRegion.root_list", "RustMachine.MatchedRegion.direct_listed",
    "RustMachine.MatchedRegion.batch_listed",
    "support.root_append", "support.key_append", "support.direct_list", "support.batch_list",
    "RustMachine.GkrRead.at_lookup", "RustMachine.MatchedRegion.printed",
    "RustMachine.printed_sum", "RustMachine.field_complete", "RustMachine.Combined.posted",
    "RustMachine.combined_local", "RustMachine.finished_size",
    "RustMachine.BatchBuilt.projection",
    "RustMachine.keys_before", "RustMachine.lookup_request", "RustMachine.width_sources",
    "RustMachine.MatchedRegion.lookup_indices", "RustMachine.MatchedRegion.lookup_width",
    "RustMachine.slot_width", "RustMachine.BatchBuilt.terminal",
    "RustMachine.SoloBuilt.terminal",
    "RustMachine.MatchedRegion.registration", "RustMachine.StoredStages.stage",
    "RustMachine.copied_pair_value", "RustMachine.StageAt.slot", "RustMachine.copied_word",
    "RustMachine.StageAt.response", "RustMachine.copied_broadcast",
    "RustMachine.packed_broadcast", "RustMachine.StageAt.query",
    "RustMachine.packedQuery_inj", "RustMachine.packedProduct_inj", "RustMachine.retained_inj",
    "RustMachine.Includes.protocol", "RustMachine.Includes.stage",
    "RustMachine.MatchedRegion.builder", "RustMachine.MatchedRegion.batch_built",
    "RustMachine.MatchedRegion.solo_built",
    "support.block_values", "support.direct_claims",
    "support.individual_entries", "support.direct_switch",
    "support.direct_rotation",
    "support.factor_slots", "support.reps_rows",
    "support.clone_vec", "support.clone_base", "support.clone_matrix",
    "support.clone_pair", "support.one_item", "support.with_tail_values",
    "support.filling", "support.Grown.nil", "support.Grown.push",
    "support.GroupedRows.add", "support.lookup_part",
    "support.lookup_by_gate", "support.coefficient_part",
    "support.coefficient_by_gate", "support.key_row_copy",
    "support.branched", "support.assembled",
    "RustMachine.MeteredExecution.scripts", "RustMachine.Scripts.exact_history",
    "RustMachine.WithinPlan.scripted", "RustMachine.source_scripted",
    "RustMachine.compiled_scripted",
    "RustMachine.PrefixChecks.summary", "RustMachine.LastChecks.summary",
    "RustMachine.Stamps.one", "RustMachine.Stamps.many", "RustMachine.OneGate.cuts",
    "RustMachine.ManyGates.cuts", "RustMachine.FullSchedule.scripts",
    "RustMachine.Region.opening_input", "RustMachine.MatchedRegion.page_zero",
    "RustMachine.GkrRead.length", "RustMachine.GkrRead.played", "RustMachine.GkrRead.main",
    "RustMachine.GkrRead.key", "RustMachine.linked_plan", "RustMachine.Billed.empty_effective",
    "RustMachine.Invoked.endpoints", "RustMachine.Joint.connected", "RustMachine.Connected.cuts",
    "RustMachine.Cuts.partition", "RustMachine.Cuts.main_jobs", "RustMachine.Cuts.key_jobs",
    "RustMachine.Early.single", "RustMachine.Early.many", "RustMachine.SoloPhase.main",
    "RustMachine.BatchPhase.main", "RustMachine.KnownRows.length",
    "RustMachine.KnownRows.decoded", "RustMachine.SoloPhase.keySize",
    "RustMachine.SoloPhase.key_seen", "RustMachine.SoloPhase.key_checked",
    "RustMachine.TrialsRead.component_test", "RustMachine.BatchPhase.keySize",
    "RustMachine.BatchPhase.key_seen", "RustMachine.BatchPhase.key_checked",
    "RustMachine.DirectProduct.read", "RustMachine.ProductSeries.simple_read",
    "RustMachine.ProductSeries.trials_read", "RustMachine.solo", "RustMachine.multiple_trials",
    "RustMachine.ProductsDone.solo_read", "RustMachine.ProductsDone.batch_read",
    "RustMachine.known_row", "RustMachine.Early.lead",
    "RustMachine.array_tested", "RustMachine.Rotations.rows", "RustMachine.Extractions.rows",
    "RustMachine.combined_array", "RustMachine.FusedRows.decoded",
    "RustMachine.FusedRows.checked", "RustMachine.KeyRows.decoded",
    "RustMachine.KeyRows.checked", "RustMachine.flatten_one", "RustMachine.FusedRows.single",
    "RustMachine.KeyRows.single",
    "RustMachine.Accumulation.observed", "RustMachine.GateRow.decoded",
    "RustMachine.situated_gate", "RustMachine.KeyRow.decoded", "RustMachine.situated_key",
    "RustMachine.label_extension", "RustMachine.label_prefix", "RustMachine.Gap.record",
    "RustMachine.followed", "RustMachine.joined_lists", "RustMachine.PrefixChecks.observed",
    "RustMachine.PrefixChecks.decoded", "RustMachine.PrefixChecks.length",
    "RustMachine.encoded_coins", "RustMachine.UnitAt.size", "RustMachine.UnitAt.evaluated",
    "RustMachine.UnitAt.read_product", "RustMachine.combined_run", "RustMachine.combined_test",
    "RustMachine.encoded_component", "RustMachine.fused_test", "RustMachine.prefix_tested",
    "RustMachine.Gap.names", "RustMachine.Gap.stamp", "RustMachine.position_top",
    "RustMachine.blank", "RustMachine.CoordinateReads.stamp", "RustMachine.PointRead.observed",
    "RustMachine.ZeroAt.observed", "RustMachine.ProductSeries.position",
    "RustMachine.UnitAt.observed", "RustMachine.DirectProduct.position",
    "RustMachine.ProductsDone.position", "RustMachine.Accumulation.position",
    "RustMachine.Rotated.position", "RustMachine.Gates.collect_from",
    "RustMachine.Gates.collect", "RustMachine.KnownAt.bill", "RustMachine.KnownAt.position",
    "RustMachine.Early.parts", "RustMachine.Early.position", "RustMachine.Rotations.position",
    "RustMachine.PrefixChecks.position", "RustMachine.LastChecks.position",
    "RustMachine.FullSchedule.stamps",
    "RustMachine.ParentSegment.segment", "RustMachine.Window.top", "RustMachine.Fork.top",
    "RustMachine.MatchedRegion.top", "RustMachine.parent_parts",
    "RustMachine.FullSchedule.parent_parts",
    "RustMachine.Unaffected.offset_eq", "RustMachine.Gap.refl", "RustMachine.Gap.trans",
    "RustMachine.Quiet.gap", "RustMachine.gap_chain", "RustMachine.gap_child",
    "RustMachine.fees_eq", "RustMachine.exact_allowance", "RustMachine.ExecutionAt.inspected",
    "RustMachine.ExecutionAt.split", "RustMachine.ExecutionAt.accepted",
    "RustMachine.Start.program", "RustMachine.ExecutionAt.actual",
    "RustMachine.WithinPlan.execution",
    "RustMachine.match_addresses", "RustMachine.CompleteRun.metered",
    "RustMachine.source_metered", "RustMachine.compiled_metered",
    "RustMachine.RoleRun.budget", "RustMachine.ComputedPhases.budget",
    "RustMachine.dispatch_meter", "RustMachine.RoleRun.opening_meter",
    "RustMachine.RoleRun.confirmed",
    "RustMachine.RoundAt.meter", "RustMachine.Sequence.meter", "RustMachine.WhirAt.meter",
    "RustMachine.Header.rows", "RustMachine.Computation.admit_rows",
    "RustMachine.LastChecks.bill", "RustMachine.Detailed.last_checks",
    "RustMachine.CompleteRun.phases", "RustMachine.match_draws", "RustMachine.GkrRead.full",
    "RustMachine.FullSchedule.intervals", "RustMachine.FullSchedule.scheduled",
    "RustMachine.full_schedule",
    "RustMachine.prime_words", "RustMachine.half_read", "RustMachine.prefix_test",
    "RustMachine.PrefixChecks.bill", "RustMachine.prefixed_rotation",
    "RustMachine.Accumulation.bill", "RustMachine.accumulated", "RustMachine.monomial_at",
    "RustMachine.rotation_at", "RustMachine.Rotated.bill", "RustMachine.Rotations.bill",
    "RustMachine.direct_rotation", "RustMachine.batch_rotation",
    "RustMachine.UnitAt.bill", "RustMachine.extraction_at", "RustMachine.Extractions.bill",
    "RustMachine.direct_extraction", "RustMachine.batch_extraction",
    "RustMachine.Detailed.extractions",
    "RustMachine.ProductsDone.bill", "RustMachine.Early.bill", "RustMachine.direct_early",
    "RustMachine.batch_early", "RustMachine.Detailed.early",
    "RustMachine.Includes.zero", "RustMachine.Includes.worker", "RustMachine.Includes.point",
    "RustMachine.Invoked.additional", "RustMachine.PointRead.bill", "RustMachine.known_read",
    "RustMachine.acc_read", "RustMachine.gate_known", "RustMachine.known_batch",
    "RustMachine.known_direct",
    "RustMachine.gate_played", "RustMachine.visit_thread", "RustMachine.gate_loop",
    "RustMachine.Gates.weaken", "RustMachine.Gates.billed", "RustMachine.Gates.walk",
    "RustMachine.Gates.indexed",
    "RustMachine.coordinate_spent", "RustMachine.draw_coordinates", "RustMachine.matrix_draw",
    "curves.point_steps", "curves.point_drawn",
    "curves.visit_steps", "curves.traversed",
    "RustMachine.Includes.packed", "RustMachine.unit_creator", "RustMachine.terminal_eval",
    "RustMachine.Exam.terminal", "RustMachine.examined", "RustMachine.DirectProduct.bill",
    "RustMachine.simple_product", "RustMachine.Exam.plain_checked",
    "RustMachine.Exam.plain_seen", "RustMachine.single_product",
    "RustMachine.relation_degree", "RustMachine.validations_quiet", "RustMachine.Taus.keep",
    "RustMachine.form_compute", "RustMachine.series_compute", "RustMachine.WeightCall.size",
    "RustMachine.weighting", "RustMachine.product_run", "RustMachine.ProductRun.split",
    "RustMachine.ProductRun.bill", "RustMachine.posted_products", "RustMachine.before_products",
    "RustMachine.Includes.same", "RustMachine.Includes.left", "RustMachine.Includes.right",
    "RustMachine.Includes.region", "RustMachine.Includes.foreign", "RustMachine.packedShape_inj",
    "RustMachine.packedRows_inj", "RustMachine.zeroWords_inj", "RustMachine.sharedWords_inj",
    "RustMachine.curvePair_inj", "RustMachine.curvePoint_inj", "RustMachine.zeroOutput_inj",
    "RustMachine.captured", "RustMachine.packed_builder", "RustMachine.packed_powers",
    "RustMachine.packed_results", "RustMachine.packed_zero",
    "RustMachine.project_left", "RustMachine.project_right", "RustMachine.child_left",
    "RustMachine.chain_left", "RustMachine.adapt_left", "RustMachine.front_left",
    "RustMachine.detailed", "RustMachine.invoke_detailed", "RustMachine.Invoked.parameters",
    "RustMachine.source_detailed",
    "RustMachine.tau_weights", "RustMachine.Taus.seen",
    "RustMachine.ProductSeries.shared_checked", "RustMachine.tau_single",
    "RustMachine.only_gate", "RustMachine.ProductSeries.single_checked",
    "RustMachine.shared_seen", "RustMachine.single_seen",
    "RustMachine.Reported.size", "RustMachine.ProductRow.length", "RustMachine.ProductRow.checked",
    "RustMachine.remaining_products", "RustMachine.product_prefix", "RustMachine.empty_series",
    "RustMachine.prepend_series", "RustMachine.collected_products",
    "RustMachine.performed_products", "RustMachine.ProductSeries.sizes", "RustMachine.ProductSeries.shown",
    "RustMachine.PrimeRead.count", "RustMachine.as_zero", "RustMachine.zero_spent",
    "RustMachine.checked_zero", "RustMachine.ZeroAt.read", "RustMachine.ZeroAt.terminal",
    "curves.shared_steps", "curves.shared_path",
    "curves.at_row", "curves.at_key", "curves.vec_preserved", "curves.laid_out",
    "curves.Layout.row", "curves.factor_layout",
    "curves.folded_steps", "curves.one_lane", "curves.folded_row_steps", "curves.folded_vector",
    "curves.in_powers", "curves.true_powers", "curves.Weighted.size", "curves.Weighted.get",
    "curves.table_loop", "curves.derived_weights",
    "RustMachine.got", "RustMachine.CalledPrime.spent", "RustMachine.CalledPrime.account",
    "RustMachine.During.beforePost", "RustMachine.Consumes.prepend", "RustMachine.other_zero",
    "RustMachine.columns_first", "RustMachine.atomic_report",
    "curves.valid_degree", "curves.checked_terminal", "curves.packed_header",
    "curves.packed_run", "curves.zero_header", "curves.sampled_points", "curves.first_coins",
    "curves.reduced_first", "curves.zero_path",
    "RustMachine.got_primes", "RustMachine.During.prime", "RustMachine.unpack_turn",
    "RustMachine.play_prefix", "RustMachine.unpacked", "RustMachine.played",
    "RustMachine.last_prime", "RustMachine.prime_read", "RustMachine.PrimeRead.named",
    "RustMachine.PrimeRead.bill", "RustMachine.PrimeRead.parent", "RustMachine.PrimeRead.record",
    "RustMachine.PrimeRead.actual", "RustMachine.Reported.join",
    "RustMachine.PrimeRead.reported", "RustMachine.Quiet.reported", "RustMachine.Posted.change",
    "RustMachine.Posted.ignored", "RustMachine.Reported.prepend",
    "curves.Correct.nil", "curves.Correct.step", "curves.accepted", "curves.Aligned.passed",
    "curves.larger", "curves.max_loop", "curves.maximum", "curves.plateau", "curves.peak",
    "curves.geometry_degree", "curves.reduced_degree", "curves.c_mul", "curves.c_sub",
    "curves.degree_at", "curves.first_degree", "curves.rest_degree",
    "curves.forming", "curves.formed_shape", "curves.copied", "curves.with_factor",
    "curves.forming_rest", "curves.reduction",
    "curves.term_steps", "curves.factor_term", "curves.lane_steps", "curves.lane",
    "curves.terms_loop", "curves.expression_value", "curves.output", "curves.identical",
    "curves.compared", "curves.terminal",
    "curves.column_path", "curves.column", "curves.adjusted_next", "curves.adding",
    "curves.sum_columns", "curves.combine_next", "curves.eq_loop", "curves.equality",
    "curves.dot", "curves.action", "curves.moving", "curves.column_loop",
    "curves.played_loop", "curves.rounds",
    "curves.partial_next", "curves.partial_done", "curves.claim_lane", "curves.claim",
    "curves.mixed_values", "curves.round_loop", "curves.next_values",
    "curves.flat_at", "curves.packed_rows", "curves.cell", "curves.coin_loop",
    "curves.section_values", "curves.first_parts", "curves.Columns.read",
    "curves.Columns.length", "curves.at_point", "curves.points",
    "curves.checked_at", "curves.checked", "curves.boundary_at", "curves.boundary_rows",
    "curves.first_check",
    "curves.all_lengths", "curves.dimensions", "curves.Lines.atRow", "curves.Lines.length",
    "curves.addend",
    "curves.next_row", "curves.row_meaning", "curves.pair_steps", "curves.formed", "curves.pair",
    "curves.value_at", "curves.append_value", "curves.split_value", "curves.append_row",
    "curves.row_steps",
    "curves.factor_at", "curves.full_row", "curves.selected", "curves.produce", "curves.weights",
    "curves.product_as_basis", "curves.node_at", "curves.multiplying", "curves.coefficient",
    "curves.compare_field", "curves.scanning", "curves.interpolation", "curves.polynomial",
    "curves.decoded",
    "curves.factorial_loop", "curves.factorial_value", "curves.decrease",
    "curves.division_value", "curves.descending", "curves.off_nodes",
    "curves.canonical", "curves.canonical_eq", "curves.cmp", "curves.nonzero",
    "curves.denominator", "curves.plus", "curves.minus", "curves.subtract", "curves.times",
    "curves.multiply", "curves.negation", "curves.divide", "curves.one", "curves.zero",
    "RustMachine.logical_size", "RustMachine.Compared.assigned",
    "RustMachine.MatchedRegion.lookup", "RustMachine.Joint.lookups",
    "RustMachine.Agreed.trans", "RustMachine.Incoming.transport", "RustMachine.SentList.agreed",
    "RustMachine.digit_agreed", "RustMachine.VerifiedDirect.context",
    "RustMachine.CheckedGates.clean", "RustMachine.VerifiedBatch.context",
    "RustMachine.ComparisonResult.window", "RustMachine.Window.registry",
    "RustMachine.Unaffected.incoming", "RustMachine.Start.incoming", "RustMachine.Invoked.ready",
    "RustMachine.Joint.ready",
    "RustMachine.Start.empty_header",
    "RustMachine.parked_kept", "RustMachine.Steps.parked", "RustMachine.Steps.parent",
    "RustMachine.Link.parked", "RustMachine.Finish.resume", "RustMachine.MultFork.nested",
    "RustMachine.Registration.advance", "RustMachine.Evaluated.parent",
    "RustMachine.fixed_messages", "RustMachine.digest_messages", "RustMachine.allowed_events",
    "RustMachine.Unaffected.rfl", "RustMachine.Unaffected.trans", "RustMachine.Unaffected.bill",
    "RustMachine.unaffected_leaf", "RustMachine.unaffected_chain",
    "RustMachine.unaffected_child", "RustMachine.unaffected_call", "RustMachine.adapt_keeps",
    "RustMachine.initialized_keeps", "RustMachine.Invoked.introductions",
    "RustMachine.RoleRun.registry_pre", "RustMachine.RoleRun.registry_post",
    "RustMachine.RoleRun.key_return",
    "RustMachine.clean_script", "RustMachine.Played.clean", "RustMachine.Closing.sealed",
    "RustMachine.Evaluated.sealed", "RustMachine.Sealed.strict", "RustMachine.between_children",
    "RustMachine.Evaluated.increments", "RustMachine.ComparisonResult.increments",
    "RustMachine.Compared.increments", "RustMachine.Joint.placement",
    "RustMachine.MatchedRegion.terminal",
    "RustMachine.Steps.children", "RustMachine.Steps.carry", "RustMachine.Link.finish_log",
    "RustMachine.Finish.recorded", "RustMachine.Region.increments",
    "RustMachine.Region.finished", "RustMachine.Region.retrieve",
    "RustMachine.root_claim_count", "RustMachine.Compared.bill", "RustMachine.OpeningAt.matched",
    "RustMachine.MatchedRegion.bill", "RustMachine.BothRoles.joint", "RustMachine.source_roles",
    "RustMachine.compiled_roles",
    "RustMachine.base_run", "RustMachine.RoleRun.opening_at", "RustMachine.Covered.safe",
    "RustMachine.RoleRun.compared", "RustMachine.Invoked.both",
    "RustMachine.GivenSchedule.receipt",
    "RustMachine.main_parameters", "RustMachine.key_parameters", "RustMachine.role_run",
    "RustMachine.RoleRun.remaining", "RustMachine.RoleRun.progress",
    "RustMachine.RoleRun.lookup", "RustMachine.invoke_roles", "RustMachine.Invoked.before",
    "RustMachine.Invoked.switch_start",
    "RustMachine.without_role", "RustMachine.role_steps", "RustMachine.role_chain",
    "RustMachine.role_step", "RustMachine.RoleProfile.at_call",
    "RustMachine.RoleProfile.batch_setup", "RustMachine.RoleProfile.direct_setup",
    "RustMachine.ComparisonResult.bill", "RustMachine.role_lookup",
    "RustMachine.digit_lead", "RustMachine.VerifiedDirect.bill", "RustMachine.verify_direct",
    "RustMachine.bound_digit", "RustMachine.bound_many", "RustMachine.digit_head",
    "RustMachine.digit_refs", "RustMachine.borrow_count", "RustMachine.list_catalog",
    "RustMachine.gathered_roots",
    "tuples.digit_loop", "tuples.digit_order",
    "RustMachine.gate_lead", "RustMachine.stacked_result", "RustMachine.VerifiedBatch.bill",
    "RustMachine.verify_batch",
    "RustMachine.job_fit", "RustMachine.lookup_inputs", "RustMachine.built_questions",
    "RustMachine.gate_rounding", "RustMachine.slots_calculated", "RustMachine.GateSetup.exp",
    "RustMachine.GateSetup.bound", "RustMachine.GateSetup.fits",
    "RustMachine.PackedParameters.scalar", "RustMachine.GateSetup.cut",
    "RustMachine.GateSetup.length", "RustMachine.stack_height", "RustMachine.stack_small",
    "RustMachine.GateSetup.virtual_depth",
    "RustMachine.without_stack", "RustMachine.stack_progress", "RustMachine.stack_context",
    "RustMachine.stack_committed", "RustMachine.stack_leaf", "RustMachine.stack_chain",
    "RustMachine.helper_issued", "RustMachine.stack_prior", "RustMachine.helper_cache",
    "RustMachine.stack_catalog", "RustMachine.stacked_inputs",
    "stacklog.context_hash", "stacklog.step", "stacklog.Slots.next", "stacklog.slots_loop",
    "stacklog.slots",
    "RustMachine.separated_point", "RustMachine.gate_scalar", "RustMachine.gate_sum",
    "RustMachine.CheckedGates.billed", "RustMachine.gate_lengths", "RustMachine.project_batch",
    "RustMachine.without_gates", "RustMachine.gate_progress", "RustMachine.gate_entry",
    "RustMachine.gateValues_length", "RustMachine.gate_quiet", "RustMachine.gate_digits",
    "RustMachine.gate_radix", "RustMachine.gate_gathered", "RustMachine.gate_duplicated",
    "tuples.appended_values", "tuples.append_sources", "tuples.sources_in_order",
    "tuples.shared_parameters",
    "tuples.slots_loop", "tuples.check_slots", "tuples.weighted_total",
    "tuples.row_value", "tuples.projection_read", "tuples.reads_more", "tuples.coeff_value",
    "tuples.combine_loop", "tuples.combined_value",
    "tuples.gate_factor", "tuples.gate_loop", "tuples.gate_basis", "tuples.weight_series",
    "tuples.weights_at",
    "tuples.Partition.left", "tuples.Partition.right", "tuples.Partition.gate",
    "tuples.splitter", "tuples.separated",
    "RustMachine.local_index", "RustMachine.request_eq", "RustMachine.list_uniform",
    "RustMachine.expression_eq", "RustMachine.affine_eq", "RustMachine.list_linear",
    "RustMachine.rotation_registration", "RustMachine.switch_registration",
    "tuples.boundary", "tuples.carry_top", "tuples.key_linear", "tuples.switch_loop",
    "tuples.switch_catalog",
    "tuples.carry_bit", "tuples.first_row", "tuples.further_rows", "tuples.transition_rows",
    "tuples.table_at", "tuples.key_indices",
    "tuples.assignment", "tuples.Listed.push", "tuples.rotation_loop", "tuples.rotation_catalog",
    "tuples.signed_unit",
    "tuples.entries", "tuples.push_row", "tuples.completed", "tuples.lower_rows",
    "tuples.lower_table", "tuples.singleton_rows", "tuples.upper_table", "tuples.guard_table",
    "RustMachine.Evaluated.bill", "RustMachine.evaluate_lookup",
    "RustMachine.Played.point_length", "RustMachine.Algorithm.point",
    "RustMachine.Algorithm.marked", "RustMachine.Algorithm.pulled",
    "RustMachine.Algorithm.projected", "RustMachine.Algorithm.terminal",
    "RustMachine.all_represented", "RustMachine.alias_pass", "RustMachine.returning",
    "RustMachine.validation", "RustMachine.Closing.bill", "RustMachine.complete_terminal",
    "RustMachine.matrixWire_inj", "RustMachine.sourceValues_inj", "RustMachine.ticket_inj",
    "RustMachine.mask_inj", "RustMachine.without_terminal", "RustMachine.underlying",
    "RustMachine.supersede",
    "RustMachine.inspects_main", "RustMachine.inspects_key", "RustMachine.slot_list_eq",
    "RustMachine.Uniform.all_used",
    "tuples.marked", "tuples.markers0", "tuples.markers1", "tuples.markers2", "tuples.used_one",
    "tuples.used_loop", "tuples.referred",
    "tuples.Aliases.more", "tuples.Aliases.repeated", "tuples.checked_aliases_loop",
    "tuples.checked_aliases",
    "tuples.values_agree", "tuples.consistent", "tuples.matched_root",
    "tuples.no_matrix", "tuples.selection_loop", "tuples.claimed",
    "dense.sum", "dense.prod", "dense.product", "dense.difference", "dense.symbol",
    "dense.formed", "dense.step", "dense.byEight", "dense.modEight", "dense.coefficient",
    "dense.submitted", "dense.matrix_of_columns", "dense.Built.push", "dense.Built.rows_eq",
    "dense.columns_loop", "dense.multiply", "dense.pair", "dense.shifted", "dense.low",
    "dense.chosen", "dense.suffix_step", "dense.lane_loop", "dense.lane", "dense.selector_loop",
    "dense.selected", "dense.factor", "dense.dot_full", "dense.column_loop", "dense.product_rows",
    "dense.multiplied", "dense.remaining", "dense.built_rows",
    "dense.source", "dense.at_query", "dense.covered", "dense.Correct.broadcast",
    "RustMachine.terms_inj", "RustMachine.linear_inj", "RustMachine.actual_form",
    "RustMachine.uses_main", "RustMachine.uses_key", "RustMachine.forms_match",
    "RustMachine.Uniform.slots_at", "RustMachine.Played.degree", "RustMachine.Played.compared",
    "RustMachine.project_values", "RustMachine.Projection.entries",
    "RustMachine.Projection.sent", "RustMachine.Played.leaves", "RustMachine.column_bytes",
    "RustMachine.printed_sources",
    "tuples.checked_at", "tuples.checked_leaf",
    "tuples.named_value", "tuples.pow_at", "tuples.direct_sum", "tuples.direct_equation",
    "tuples.affine_sum", "tuples.affine_equation", "tuples.scalar_form", "tuples.leaf_equation",
    "tuples.canonical_eq", "tuples.copied", "tuples.read_coefficients", "tuples.source_element",
    "tuples.element_rows", "tuples.projected_rows",
    "RustMachine.map_chain", "RustMachine.prior_call", "RustMachine.introductions",
    "RustMachine.Incoming.ready", "RustMachine.registration", "RustMachine.algorithm",
    "RustMachine.Billed.no_draws", "RustMachine.Algorithm.lead",
    "RustMachine.Algorithm.progress", "RustMachine.Algorithm.play", "RustMachine.Played.bill",
    "RustMachine.Played.read", "RustMachine.Played.decoded",
    "tuples.retained", "tuples.rows_retained", "tuples.config_retained",
    "tuples.requests_retained", "tuples.unchanged",
    "RustMachine.forall_pairs", "RustMachine.slot_list", "RustMachine.slots_selected",
    "RustMachine.as_manifest", "RustMachine.source_head", "RustMachine.SentList.join",
    "RustMachine.Same.sent", "RustMachine.Quiet.sent", "RustMachine.Posted.sent",
    "RustMachine.SentList.finish", "RustMachine.messages_repeated",
    "RustMachine.SubmittedItem.written", "RustMachine.SubmittedAll.exact_list",
    "RustMachine.LookupGeometry.dimensions", "RustMachine.Registered.published",
    "RustMachine.registry_entries", "RustMachine.configured_parent",
    "RustMachine.oracleItem_inj", "RustMachine.selection_inj", "RustMachine.issuing_call",
    "RustMachine.without_registry", "RustMachine.source_contexts", "RustMachine.single_context",
    "RustMachine.submission", "RustMachine.replay_registry", "RustMachine.registry_loop",
    "RustMachine.register",
    "tuples.contexts_loop", "tuples.linked_contexts",
    "tuples.snoc", "tuples.source_order", "tuples.selected", "tuples.submitted_loop",
    "tuples.issued",
    "RustMachine.Link.start", "RustMachine.Link.bill", "RustMachine.Link.start_bill",
    "RustMachine.Link.stop_bill", "RustMachine.Finish.bill", "RustMachine.posted_fields",
    "RustMachine.link_from_fork", "RustMachine.mult_start", "RustMachine.mult_stop",
    "RustMachine.MultFork.bill", "RustMachine.MultFork.counted",
    "RustMachine.OpenCounter.register", "RustMachine.MultFork.parsed",
    "RustMachine.record_vector", "RustMachine.index_item", "RustMachine.config_value",
    "RustMachine.route_value", "RustMachine.route_item", "RustMachine.Uniform.printed",
    "RustMachine.count_item", "RustMachine.RegisteredJobs.printed", "RustMachine.term_value",
    "RustMachine.affine_value", "RustMachine.linear_value", "RustMachine.backend_value",
    "RustMachine.registry_msg", "RustMachine.printed_tasks", "RustMachine.printed_bind",
    "RustMachine.printed_linear", "RustMachine.printed_counts",
    "RustMachine.requests_inj", "RustMachine.counters_inj", "RustMachine.productPairs_inj",
    "RustMachine.productPoint_inj", "RustMachine.productPairs_len",
    "RustMachine.proofLayers_len", "RustMachine.ordinary_run", "RustMachine.product_methods",
    "RustMachine.product_progress", "RustMachine.exact_amount", "RustMachine.integer_test",
    "RustMachine.arithmetic_sequence", "RustMachine.MultArithmetic.accepted",
    "RustMachine.Calculated.result", "RustMachine.calculated", "RustMachine.Calculated.read",
    "RustMachine.GkrTape.decoded",
    "RustMachine.ordinary_main", "RustMachine.ordinary_key", "RustMachine.routed_table",
    "RustMachine.Uniform.length", "RustMachine.Uniform.once", "RustMachine.counter_eq",
    "RustMachine.validated_totals", "RustMachine.RegisteredJobs.aligned",
    "RustMachine.cubic_log", "RustMachine.layer_log", "RustMachine.tree_log",
    "RustMachine.product_target", "RustMachine.prompts_eq", "RustMachine.pair_cost",
    "RustMachine.pairBytes_eq", "RustMachine.asked", "RustMachine.cubic_sent",
    "RustMachine.top_sent", "RustMachine.evaluations_sent", "RustMachine.Consumes.join",
    "RustMachine.During.partition", "RustMachine.consumed_coin", "RustMachine.PostCoin.spent",
    "RustMachine.rec_prefix", "RustMachine.level_prefix", "RustMachine.tree_prefix",
    "RustMachine.PostCoin.delivered",
    "transitions.add", "transitions.mul", "transitions.sub", "transitions.matched",
    "transitions.value", "transitions.cubic_value", "transitions.endpoints",
    "transitions.equality_step", "transitions.divided", "transitions.speak",
    "transitions.interpolation_loop", "transitions.interpolation",
    "transitions.coordinate_steps", "transitions.coordinate_value", "transitions.full_sum",
    "transitions.summed", "transitions.get", "transitions.weighted_loop", "transitions.weighted",
    "transitions.products_loop", "transitions.inner", "transitions.divided_tail",
    "transitions.equal_loop", "transitions.equal_value", "transitions.Recurrence.length",
    "transitions.Recurrence.checks", "transitions.recurrence_loop", "transitions.recurrence",
    "transitions.vector", "transitions.cons", "transitions.begun", "transitions.moved",
    "transitions.moved_inputs", "transitions.fixedVector_eq", "transitions.fixedVector_iff",
    "transitions.readPath_step", "transitions.checked_inputs", "transitions.recorded_tree",
    "transitions.checked_loop", "transitions.tree",
    "tuples.totals_loop", "tuples.totals",
    "RustMachine.proved_prefix", "RustMachine.products_prefix", "RustMachine.one_product",
    "RustMachine.listed_products", "RustMachine.product_read",
    "RustMachine.Delivery.measured", "RustMachine.Delivery.join", "RustMachine.Delivery.prepend",
    "RustMachine.Quiet.delivery", "RustMachine.SexticRead.delivery", "RustMachine.Billed.length",
    "RustMachine.SexticRead.charged", "RustMachine.consumed", "RustMachine.During.post",
    "RustMachine.ticket", "RustMachine.TupleRead.delivery",
    "tuples.picked", "tuples.pair", "tuples.width", "tuples.repeated", "tuples.top_loop",
    "tuples.requested",
    "tuples.exp_loop", "tuples.exponentiation", "tuples.widen", "tuples.count_loop",
    "tuples.count", "tuples.product_loop_eq", "tuples.total_count", "tuples.grand",
    "RustMachine.one_token", "RustMachine.Steps.split_events", "RustMachine.During.split",
    "RustMachine.During.empty", "RustMachine.parsed_coin", "RustMachine.During.coin",
    "RustMachine.retry_tail", "RustMachine.sampled_prefix", "RustMachine.SexticRead.extend",
    "RustMachine.SexticRead.output", "RustMachine.TupleRead.bill", "RustMachine.observed_tuple",
    "tuples.add", "tuples.mul", "tuples.eq", "tuples.power_loop", "tuples.powered",
    "tuples.row_loop", "tuples.valued", "tuples.table_loop", "tuples.combined",
    "tuples.compressed", "tuples.rejected_loop", "tuples.hit", "tuples.retry", "tuples.sampled",
    "RustMachine.Billed.join", "RustMachine.Billed.finish", "RustMachine.Billed.idle",
    "RustMachine.Same.bill", "RustMachine.Quiet.bill", "RustMachine.Posted.bill",
    "RustMachine.SexticRead.bill", "RustMachine.Query.bill", "RustMachine.RowReads.bill",
    "RustMachine.QuadraticAt.bill", "RustMachine.CheckedTurn.bill", "RustMachine.FinalAt.bill",
    "RustMachine.LiftStart.bill", "RustMachine.PlainStart.bill", "RustMachine.WhirTrail.bill",
    "RustMachine.Computation.bill", "RustMachine.openingPrice_lifted",
    "RustMachine.openingPrice_plain", "RustMachine.Region.bill",
    "RustMachine.unique_move", "RustMachine.Steps.front", "RustMachine.Steps.compare",
    "RustMachine.adjacent", "RustMachine.monotone_requests", "RustMachine.Steps.position",
    "RustMachine.dispatch_delta", "RustMachine.Fork.increases", "RustMachine.Region.advance",
    "RustMachine.separated", "RustMachine.main_cast", "RustMachine.switch_cast",
    "RustMachine.paired", "RustMachine.source_packets", "RustMachine.compiled_packets",
    "RustMachine.Steps.no_charge", "RustMachine.Computation.variables",
    "RustMachine.Region.early", "RustMachine.Region.payment",
    "RustMachine.Region.early_messages", "RustMachine.Region.visible", "RustMachine.main_count",
    "RustMachine.key_count", "RustMachine.Region.paid_words", "RustMachine.Region.main_read",
    "RustMachine.switching_read", "RustMachine.Region.key_read",
    "RustMachine.Aired.join", "RustMachine.PostedLayer.matches",
    "RustMachine.Broadcast.join", "RustMachine.Broadcast.before", "RustMachine.Same.broadcast",
    "RustMachine.Quiet.broadcast", "RustMachine.Broadcast.finish",
    "RustMachine.SexticRead.broadcast", "RustMachine.Query.broadcast",
    "RustMachine.RowReads.broadcast", "RustMachine.QuadraticAt.broadcast",
    "RustMachine.CheckedTurn.broadcast", "RustMachine.FinalAt.broadcast",
    "RustMachine.erased_test", "RustMachine.lift_position", "RustMachine.switch_call",
    "RustMachine.positioned", "RustMachine.dispatched_at", "RustMachine.recovered",
    "RustMachine.recovered_both", "RustMachine.entry_offset", "RustMachine.source_regions",
    "RustMachine.compiled_parsed",
    "RustMachine.certified_region",
    "RustMachine.free_header", "RustMachine.free_digest", "RustMachine.free_call",
    "RustMachine.Start.held", "RustMachine.Start.zero", "RustMachine.Leaf.position",
    "RustMachine.Begin.position", "RustMachine.tracked_in", "RustMachine.insert_mark",
    "RustMachine.erase_mark", "RustMachine.get_mark", "RustMachine.mark_run",
    "RustMachine.Steps.prefix_log", "RustMachine.Steps.valid", "RustMachine.child_open",
    "RustMachine.initial_msg", "RustMachine.posted_claim", "RustMachine.posted_layout",
    "RustMachine.posted_transform", "RustMachine.posted_values", "RustMachine.Fork.announced",
    "RustMachine.recorded_post", "RustMachine.Notices.recorded", "RustMachine.transforms_read",
    "RustMachine.Admission.read", "RustMachine.SequenceBound.parsed",
    "RustMachine.Region.stated",
    "RustMachine.list_value", "RustMachine.usize_value", "RustMachine.option_value",
    "RustMachine.raw_value", "RustMachine.index_values", "RustMachine.physical_values",
    "RustMachine.matrix_value", "RustMachine.pair_value", "RustMachine.question_values",
    "RustMachine.layout_value", "RustMachine.slot_values", "RustMachine.Admission.matrices",
    "RustMachine.Admission.claim", "RustMachine.transform_values",
    "RustMachine.Admission.plain_cells",
    "RustMachine.scheduled_region", "RustMachine.InRange.direct", "RustMachine.counted_input",
    "RustMachine.OpeningProfile.main_shape", "RustMachine.OpeningProfile.key_shape",
    "RustMachine.Verified.regions", "RustMachine.Verified.region_outcome",
    "RustMachine.arbitrary_regions", "RustMachine.compiled_regions",
    "RustMachine.schedule_digits", "RustMachine.schedule_call", "RustMachine.recorded_schedule",
    "RustMachine.registered_dispatch", "RustMachine.Confirmed.sent",
    "RustMachine.Confirmed.plan", "RustMachine.Confirmed.ordered",
    "support.digest_agreement", "support.Census.transforms", "support.shape_left",
    "support.Data.manifest", "support.Data.ordered", "support.Census.sizes",
    "support.stage_bound",
    "support.shared_count", "support.scale_width", "support.first_index", "support.key_index",
    "support.rest_checked", "support.rotation_census", "support.switching_census",
    "support.accepted_schedule",
    "support.AtStage.checked", "support.Portion.nil", "support.Portion.cons",
    "support.Portion.append", "support.Portion.covered", "support.prefixed_stages",
    "support.fused_stages", "support.across_stages", "support.stages_length",
    "support.portion_loop", "support.fused_length", "support.fused_list", "support.key_lengths",
    "support.key_stages",
    "support.usize_index", "support.legal_slot", "support.row_slot", "support.checked_layout",
    "support.residue_size", "support.duplicated_slot", "support.split_next", "support.row_body",
    "support.ordered_rows_loop", "support.layout_ordered",
    "support.ranges", "support.extended", "support.consecutive", "support.across_add",
    "support.groups_of", "support.panels", "support.first_equal", "support.canonical_selection",
    "support.request_at", "support.same_indices", "support.exact_request",
    "RustMachine.Computation.dispatched", "RustMachine.deferred_run",
    "RustMachine.passive_event", "RustMachine.passive_trace", "RustMachine.Link.inert",
    "RustMachine.quiet_observer", "RustMachine.child_start", "RustMachine.child_end",
    "RustMachine.Finish.progress", "RustMachine.Finish.paid", "RustMachine.Fork.progress",
    "RustMachine.Fork.paid",
    "RustMachine.transformed", "RustMachine.Posts_before", "RustMachine.gamma_end",
    "RustMachine.announced_blocks", "RustMachine.maybe_post", "RustMachine.Notices.unread",
    "RustMachine.Computation.toss",
    "RustMachine.commit_inj", "RustMachine.SubmittedRoots.shared",
    "RustMachine.Computation.registered_args", "RustMachine.RegistryChecks.conditions",
    "RustMachine.RegistryChecks.sources", "RustMachine.LiftChecks.admitted",
    "RustMachine.Computation.alignment", "RustMachine.LiftChecks.physical",
    "RustMachine.Computation.admission",
    "RustMachine.classical_mode", "RustMachine.silent", "RustMachine.input_roots",
    "RustMachine.registry_checks", "RustMachine.physical_checks", "RustMachine.registry",
    "support.paired_inputs", "support.paired", "support.heights_loop", "support.height_at",
    "support.forall_at", "support.forall_target", "support.checked_matrix",
    "support.checked_pair", "support.copied_sound", "support.copied_query",
    "support.copied_queries", "support.copied_stages", "support.position_bounds",
    "support.prepared_stages", "support.map_length", "support.fits_layout", "support.admitted",
    "support.aligned",
    "support.map_loop_exact", "support.map_success",
    "support.RowMap.exact_check", "support.RowMap.expand_eq",
    "support.Positions.slots_success", "support.Positions.slots_forward",
    "support.Positions.slots_iff",
    "support.values_slot", "support.values_term", "support.values_count", "support.index_of",
    "support.prompts_at", "support.column_checked", "support.stage_good", "support.data_valid",
    "support.lifted_values", "support.plain_values",
    "support.matched_column", "support.matched_stage", "support.matched_rows",
    "support.shared_rows",
    "support.collect_entries", "support.parent_column", "support.parent_stage",
    "support.parents", "support.Written.get", "support.parent_at",
    "support.clean_words", "support.checked_product", "support.expanded", "support.claim_ok",
    "support.suffix",
    "support.RowCopy.read", "support.RowCopy.write", "support.RowCopy.expand_loop",
    "support.RowCopy.expand",
    "support.top_lane", "support.top_value", "support.layers_written", "support.top_step",
    "support.rotated", "support.same_from", "support.all_same",
    "support.base_add", "support.base_mul", "support.base_ne", "support.normalized",
    "support.Written.start", "support.Written.next", "support.copying", "support.canonical",
    "support.all_clean",
    "RustMachine.WhirAt.receipts", "RustMachine.fold_openings",
    "RustMachine.Computation.paid", "RustMachine.sparse_replay",
    "RustMachine.Computation.sparse_check", "RustMachine.Computation.cons",
    "RustMachine.check_switch", "RustMachine.Computation.check_key",
    "RustMachine.Computation.check_main",
    "RustMachine.geometry", "RustMachine.Computation.fast", "RustMachine.Computation.equations",
    "RustMachine.Computation.key_opened", "RustMachine.Computation.main_opened",
    "RustMachine.Computation.point_eq",
    "RustMachine.weight_call", "RustMachine.point_call", "RustMachine.header_check",
    "RustMachine.draw_check", "RustMachine.equal_check", "RustMachine.statement_check",
    "RustMachine.terminal_check", "RustMachine.factor_check", "RustMachine.point_check",
    "RustMachine.Computation.progress", "RustMachine.Computation.same_point",
    "RustMachine.Computation.row", "RustMachine.Computation.accounts", "RustMachine.computation",
    "RustMachine.at_run",
    "RustPack.array_injective", "RustPack.vec_injective", "RustPack.sizes_inj",
    "RustPack.scalar_inj", "RustPack.residue_inj", "RustPack.optional_inj",
    "RustPack.matrix_inj", "RustPack.pair_inj", "RustPack.claims_inj", "RustPack.stageList_inj",
    "RustPack.entry_inj", "RustPack.sparse_inj", "RustPack.questions_inj",
    "RustPack.tableValues_inj", "RustPack.layout_inj", "RustPack.layouts_inj",
    "support.selected_pair", "support.indexed_questions", "support.ntt_read",
    "support.data_count", "support.data_tables", "support.data_values", "support.index_as_slot",
    "support.Data.tags", "support.Data.selections", "support.physical_size",
    "support.stage_selection", "support.Data.inputs",
    "support.seed_cube", "support.seed_transform", "support.dispatched",
    "coordinates.get", "coordinates.copy_loop", "coordinates.copied", "coordinates.row_length",
    "coordinates.assemble_read", "coordinates.row_ext", "coordinates.assemble_components",
    "coordinates.degree", "coordinates.read_component", "coordinates.write_component",
    "coordinates.atIndex_ok", "coordinates.column_len", "coordinates.column_words",
    "coordinates.unique", "coordinates.sweep_prefix", "coordinates.copy_binding",
    "coordinates.iteration", "coordinates.advance", "coordinates.complete",
    "coordinates.prefix_run", "coordinates.extracted_eq", "coordinates.allocated",
    "coordinates.fft_data", "coordinates.first_root", "coordinates.lane_forward",
    "coordinates.read_back", "coordinates.row_value", "coordinates.input_column",
    "coordinates.coordinate_eval", "coordinates.six", "coordinates.transformed_block",
    "support.source_at", "support.matched_entry", "support.coordinate_sums",
    "support.component_value", "support.packed_index", "support.layer_row",
    "support.layer_cells", "support.layer", "support.folded", "support.acted",
    "support.query_loop", "support.queried", "support.lane_total", "support.query_total",
    "support.one_stage", "support.Tags.read", "support.mode_loop", "support.mode",
    "support.stages_loop", "support.weights",
    "support.fold_step", "support.fold_join", "support.fold_from_zero", "support.lane_at",
    "support.process_lanes", "support.process_queries", "support.compressed", "support.fits",
    "support.column_value", "support.Running.extend", "support.Running.cell",
    "support.process_rows", "support.process_columns", "support.Built.append",
    "support.process_stages", "support.target", "support.lifted", "support.plain",
    "support.at_opening", "support.terminal_row", "support.terminal_sum", "support.terminal",
    "RustMachine.Replay.after_header", "RustMachine.Replay.captured",
    "RustMachine.Replay.key_opening", "RustMachine.Replay.main_opening",
    "RustMachine.Replayed.authenticated", "RustMachine.Verified.openings",
    "RustMachine.Verified.opening_outcome", "RustMachine.arbitrary_openings",
    "RustMachine.compiled_openings",
    "RustMachine.Posted.onTape", "RustMachine.SexticRead.onTape", "RustMachine.RowReads.history",
    "RustMachine.RowReads.tapes", "RustMachine.RowReads.vector", "RustMachine.same_combine",
    "RustMachine.PlainStart.tape_header", "RustMachine.LiftStart.tape_header",
    "RustMachine.list_pair", "RustMachine.list_triple", "RustMachine.Replay.key_verified",
    "RustMachine.Replay.main_verified",
    "RustMachine.initial_depth", "RustMachine.CheckedTurn.package", "RustMachine.schedule_key",
    "RustMachine.schedule_main", "RustMachine.key_first", "RustMachine.main_first",
    "RustMachine.key_tail", "RustMachine.main_tail",
    "RustMachine.Turns.head", "RustMachine.Turns.endState", "RustMachine.CheckedTurn.root",
    "RustMachine.earlier", "RustMachine.CheckedTurn.layer", "RustMachine.final_root",
    "RustMachine.Terminated.layer", "RustMachine.pending_eq", "RustMachine.Pages.shift",
    "RustMachine.Pages.advance", "RustMachine.LayerReply.advance", "RustMachine.LayerTest.final",
    "RustMachine.CheckedTurn.base", "RustMachine.base_schedule", "RustMachine.Pages.initial",
    "RustMachine.Pages.onTape", "RustMachine.Quiet.onTape", "RustMachine.Same.onTape",
    "RustMachine.Steps.count", "RustMachine.Steps.more_inputs", "RustMachine.Steps.still",
    "RustMachine.Steps.one", "RustMachine.Covered.lookup", "RustMachine.SexticRead.named",
    "RustMachine.SexticRead.actual", "RustMachine.Query.named", "RustMachine.raw_list",
    "RustMachine.QuadraticAt.named", "RustMachine.ranked_indices",
    "RustMachine.CheckedTurn.progress", "RustMachine.Turns.progress",
    "RustMachine.CheckedTurn.pages", "RustMachine.FinalAt.history", "RustMachine.FinalAt.pages",
    "RustMachine.flat_coefficients", "RustMachine.plain_powers", "RustMachine.Header.atPoint",
    "RustMachine.Reads.replay", "RustMachine.Verified.replayed", "RustMachine.within_width",
    "RustMachine.Verified.outcomes", "RustMachine.arbitrary_whir", "RustMachine.compiled_whir",
    "RustMachine.RoundAt.progress", "RustMachine.RoundAt.scanned", "RustMachine.WhirAt.ready",
    "RustMachine.step_root", "RustMachine.RoundAt.responses", "RustMachine.RoundAt.turn",
    "RustMachine.CheckedTurn.follows", "RustMachine.Sequence.turns", "RustMachine.dimensions",
    "RustMachine.PointAt.env", "RustMachine.Weight.correct", "RustMachine.WhirAt.replay",
    "RustMachine.realizes_start", "RustMachine.latest", "RustMachine.Update.realizes",
    "RustMachine.WeightsAt.dot", "RustMachine.Realizes.plain", "RustMachine.Realizes.lifted",
    "RustMachine.strict_poly",
    "RustMachine.final_size", "RustMachine.cosets_at", "RustMachine.weights_at",
    "RustMachine.totals_at", "RustMachine.WhirAt.terminated",
    "RustMachine.capture_point",
    "progress.coset_loop", "progress.cosets", "progress.term", "progress.power_loop",
    "progress.power_term", "progress.contributions", "progress.shifted_total",
    "progress.weight_dot", "progress.contraction", "progress.plain_total", "progress.lift_total",
    "progress.drop_decode", "progress.scale_loop", "progress.Filled.push",
    "progress.double_cube", "progress.build_cube", "progress.final_weights",
    "progress.equal", "progress.subtract", "progress.cube_sweep", "progress.shrink",
    "progress.cube_layers", "progress.evaluation",
    "RustMachine.Quiet.trans", "RustMachine.cube_invoked", "RustMachine.callback_at",
    "RustMachine.terminal_quiet",
    "RustMachine.shift_same", "RustMachine.round_same", "RustMachine.shift_at",
    "RustMachine.next_at", "RustMachine.RoundAt.computed", "RustMachine.drawnAt_eq",
    "RustMachine.ShiftAt.conforms", "RustMachine.Computed.sumcheck",
    "RustMachine.Computed.equations",
    "RustMachine.requested", "RustMachine.Physical.cells", "RustMachine.Physical.flattened",
    "RustMachine.response_opened", "RustMachine.WhirAt.primary", "RustMachine.first_replies",
    "RustMachine.details_blocks", "RustMachine.later_replies", "RustMachine.domain_width",
    "RustMachine.observed_root", "RustMachine.reply_at", "RustMachine.ReplyAt.initial",
    "RustMachine.ReplyAt.later",
    "units.dot_one", "units.inner_loop", "units.outer_loop", "units.source", "units.mixture",
    "wide.mapped", "wide.scaled", "wide.scale_value",
    "progress.half_value", "progress.block_result",
    "wide.inverse.canon", "wide.inverse.times", "wide.inverse.square_value", "wide.inverse.step",
    "wide.inverse.repeat_square", "wide.inverse.word32", "wide.inverse.mode",
    "wide.inverse.accumulated", "wide.inverse.chain", "wide.inverse.division",
    "progress.usize_size", "progress.usize_cast", "progress.usize_shift", "progress.two_width",
    "progress.inverse_mask", "progress.merge_index", "progress.inverse_factor", "progress.write",
    "progress.Sweep.next", "progress.found_value", "progress.butterfly", "progress.layer_loop",
    "progress.layers", "progress.folded",
    "squaring.run", "squaring.generator",
    "progress.product", "progress.embedded", "progress.diff", "progress.reversed_toNat",
    "progress.width_eq", "progress.reversed", "progress.raised", "progress.halved",
    "progress.low", "progress.pow_loop", "progress.powered", "progress.point_value",
    "progress.shift_loop", "progress.source", "progress.fetch_eq", "progress.Shifted.conforms",
    "RustMachine.per_value", "RustMachine.shared_value", "RustMachine.per_row",
    "RustMachine.index_height", "RustMachine.index_offset", "RustMachine.lift_value",
    "RustMachine.PlainHeader.seed", "RustMachine.LiftHeader.seed", "RustMachine.Header.seed",
    "progress.extend", "progress.start", "progress.next",
    "claims.base_correct", "claims.base_zero", "claims.base_one", "claims.powered",
    "claims.shared", "claims.inner_loop", "claims.outer_loop", "claims.mixed", "claims.lifted",
    "RustMachine.SexticRead.concrete", "RustMachine.oneRow_inv", "RustMachine.row_reads",
    "RustMachine.row_draws", "RustMachine.zero_factor", "RustMachine.initialized",
    "RustMachine.first_sum", "RustMachine.plain_draw", "RustMachine.RowLayout.vector",
    "RustMachine.RowLayout.total_eq", "RustMachine.lift_draw", "RustMachine.WhirAt.plain_header",
    "RustMachine.WhirAt.lift_header", "RustMachine.WhirReads.headers",
    "RustMachine.Verified.headers",
    "RustMachine.directRead",
    "rowdraws.produced", "rowdraws.source",
    "RustMachine.fits", "RustMachine.vectorValue", "RustMachine.scalarValue",
    "RustMachine.digestValue_correct", "RustMachine.indexValue_correct",
    "RustMachine.flatValue_correct", "RustMachine.nestedValue_correct",
    "RustMachine.Grouping.metadata", "RustMachine.BoundRoots.committed",
    "RustMachine.tuple_fields", "RustMachine.instance_args", "RustMachine.plain_instance",
    "RustMachine.nested_valid", "RustMachine.lift_instance", "RustMachine.deep_instance",
    "RustMachine.Physical.size", "RustMachine.Physical.read", "RustMachine.Physical.ordered",
    "RustMachine.Physical.width", "RustMachine.Physical.verified",
    "RustMachine.WhirAt.base_read", "RustMachine.WhirReads.base_checks",
    "RustMachine.Verified.base_checks",
    "RustMachine.workers", "RustMachine.callback", "RustMachine.Located.group",
    "RustMachine.tableValue_injective", "RustMachine.every_group", "RustMachine.baseWidth",
    "RustMachine.basePositive", "RustMachine.WhirAt.scanned", "RustMachine.Scanned.sent",
    "RustMachine.WhirAt.matches", "RustMachine.Publication.nodup",
    "RustMachine.Located.projected",
    "tablescan.counts", "tablescan.extended", "tablescan.joined", "tablescan.hashed",
    "tablescan.sized", "tablescan.computed", "tablescan.source", "tablescan.Checked.verified",
    "RustMachine.Same.refl", "RustMachine.Same.trans", "RustMachine.hash_leaf",
    "RustMachine.hash_only", "RustMachine.token_hash", "RustMachine.Issued.cached",
    "RustMachine.Encoded.cached", "RustMachine.projected_call", "RustMachine.quiet_layout",
    "RustMachine.quiet_group", "RustMachine.began", "RustMachine.roots_same",
    "RustMachine.numbers_same", "RustMachine.bound_roots", "RustMachine.BoundRoots.links_at",
    "RustMachine.Sequence.progress", "RustMachine.WhirAt.continues", "RustMachine.WhirAt.linked",
    "binding.plain", "binding.lifted", "binding.next", "binding.scan", "binding.source",
    "RustMachine.pack_invocation", "RustMachine.WhirAt.grouping", "RustMachine.row_invocation",
    "RustMachine.WhirAt.heights", "RustMachine.RowLayout.at_row", "RustMachine.WhirAt.physical",
    "RustMachine.WhirAt.resolved", "RustMachine.WhirReads.groups", "RustMachine.Verified.groups",
    "heights.snoc", "heights.checkedAdd", "heights.extend", "heights.scan", "heights.source",
    "packing.seek_one", "packing.seek", "packing.selected", "packing.update", "packing.reserve",
    "packing.written", "packing.insert", "packing.widen32", "packing.scan", "packing.source",
    "packing.resolved", "packing.projected.success", "packing.projected.sized",
    "packing.projected.read_u32", "packing.projected.reply", "packing.projected.accepted",
    "packing.projected.executed",
    "RustMachine.posted", "RustMachine.flipped", "RustMachine.fetched", "RustMachine.sampled",
    "RustMachine.visits", "RustMachine.traversal", "RustMachine.Located.body",
    "RustMachine.InOrder.split", "RustMachine.root_post", "RustMachine.eval_post",
    "RustMachine.poly_post", "RustMachine.degree", "RustMachine.sorting", "RustMachine.queried",
    "RustMachine.authenticate", "RustMachine.published", "RustMachine.native_sum",
    "RustMachine.reduced", "RustMachine.actual_round", "RustMachine.series",
    "RustMachine.actual_final", "RustMachine.whir_reads", "RustMachine.Verified.publications",
    "RustMachine.invoked",
    "RustMachine.Located.checked", "RustMachine.Located.fixed_hash", "RustMachine.Located.block",
    "RustMachine.Located.extension", "RustMachine.Located.ranked", "RustMachine.opened",
    "RustMachine.predecessor", "RustMachine.count_rounds", "RustMachine.PublicSchedule.profile",
    "fixed.source", "fixed.prefix_bytes",
    "opening.collected", "opening.source", "opening.Leaves.blocks", "opening.Leaves.hashed",
    "opening.Checked.verified",
    "leaf.source", "leaf.sized",
    "ranking.update", "ranking.unique", "ranking.step", "ranking.scanned", "ranking.source",
    "ranking.ordered", "ranking.ranked", "ranking.Ranked.gather",
    "RustMachine.byte_trace", "RustMachine.Located.bytes_call", "RustMachine.Located.samples",
    "RustMachine.Draws.present", "RustMachine.Draws.position", "RustMachine.observed",
    "RustMachine.read_rounds", "RustMachine.final_path", "RustMachine.Verified.paths",
    "positions.truncated_mask", "positions.loaded", "positions.octet", "positions.step",
    "positions.sampled", "positions.source",
    "RustMachine.placed", "RustMachine.Located.invocation", "RustMachine.Located.read",
    "RustMachine.Located.node", "RustMachine.Located.authenticated",
    "RustMachine.Verified.authentication",
    "nodes.le32", "nodes.header", "nodes.internal", "nodes.sound",
    "branches.shifted", "branches.sorted", "branches.zip_loop", "branches.truncate",
    "branches.body", "branches.layer", "branches.layers", "branches.accepted",
    "RustMachine.event",
    "RustMachine.Steps.trace",
    "RustMachine.Located.reset",
    "RustMachine.Located.scalar",
    "RustMachine.Verified.trace",
    "RustMachine.Verified.logged",
    "RustMachine.Verified.digest",
    "RustMachine.Steps.returned", "RustMachine.tracked", "RustMachine.interval",
    "RustMachine.quadratic_segment", "RustMachine.sparse_segment", "RustMachine.OnTape.answers",
    "RustMachine.all_quadratics", "RustMachine.all_pairs", "RustMachine.endpoints",
    "RustMachine.any_proof", "RustMachine.any_instance", "RustMachine.decoded_instance",
    "RustMachine.Verified.replay", "RustMachine.Verified.history",
    "RustMachine.Verified.ordered", "RustMachine.Verified.stable",
    "RustMachine.Verified.answers",
    "sparse.projected", "sparse.step", "sparse.traversed", "sparse.source", "sparse.Posted.inputs",
    "sparse.Steps.batch", "sparse.verified", "sparse.Verified.published", "sparse.Verified.final",
    "RustFold.reduced", "RustFold.opening", "RustFold.both", "RustFold.any_proof",
    "RustFold.any_instance", "RustFold.decoded_instance",
    "RustRounds.checked", "RustRounds.one", "RustRounds.every", "RustRounds.opening",
    "RustRounds.both", "RustRounds.any_proof", "RustRounds.any_instance",
    "RustRounds.decoded_instance",
    "HasteBootsSamplerDiagnostic.diagnostic_field_request",
    "HasteBootsSamplerDiagnostic.goldilocks_sampler_configuration",
    "wide.add_value", "wide.sub_value", "wide.mul_value", "wide.eq_value",
    "wide.flags", "wide.single", "wide.residue", "wide.residue160",
    "wide.add160_exact", "wide.seven160_exact", "wide.convolution",
    "wide.specialized", "wide.added", "wide.subtracted", "wide.multiplied",
    "wide.compared", "wide.arithmetic",
    "quadratic.Arithmetic.eval", "quadratic.Arithmetic.sum", "quadratic.traversed",
    "visit.all_rounds", "visit.Visits.atIndex",
    "quadratic.source", "quadratic.Steps.endpoints", "quadratic.Posted.inputs",
    "quadratic.Steps.batch", "quadratic.verified",
    "RustSample.source", "stream.framed", "stream.initial", "stream.checkpoint",
    "stream.challenge", "stream.fork", "stream.finish", "stream.append",
    "stream.start", "stream.draw", "stream.final_frame", "stream.lifted",
    "stream.vector", "stream.field", "stream.lower", "stream.restore", "stream.realized",
    "RustCommands.Move.simulate", "RustCommands.Execution.simulate",
    "RustCommands.Execution.finite", "RustCommands.Execution.ordered", "RustCommands.Execution.walk",
    "RustCommands.backward", "RustCommands.exact_run",
    "RustCommands.Execution.stable", "RustCommands.accepts",
    "profile.project", "RustKernels.any_proof", "RustKernels.any_decode",
    "RustKernels.any_instance", "RustKernels.decoded_instance",
    "group.byte_digits", "group.key_digits", "group.count", "group.groups", "group.joined",
    "group.rotation_group", "group.switching_group",
    "wiring.validation", "wiring.Concrete.gold_eq", "wiring.Concrete.matched",
    "wiring.Concrete.gold_add", "wiring.Concrete.gold_neg", "wiring.Concrete.dense",
    "wiring.Concrete.nand", "wiring.Concrete.program_nand",
    "RustKernels.prefixed", "RustKernels.arbitrary_wired", "RustKernels.trailer",
    "RustKernels.direct_columns", "RustKernels.arbitrary_direct",
]


def check_axioms(log):
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for theorem in THEOREMS:
        pattern = rf"'{re.escape(theorem)}' depends on axioms: \[([^\]]*)\]"
        found = re.findall(pattern, log)
        if len(found) == 1 and set(map(str.strip, found[0].split(","))) <= allowed:
            continue
        if not found and f"'{theorem}' does not depend on any axioms" in log:
            continue
        raise RuntimeError(f"unexpected or missing axiom report for {theorem}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rust-root", type=Path, default=ROOT.parent / "HasteBoots")
    parser.add_argument("--backend", type=Path, default=ROOT / "build/aeneas-probe",
                        help="local git checkout containing the pinned Aeneas commit")
    parser.add_argument("--backend-lib", type=Path,
                        help="reuse a previously built runtime below the project root")
    args = parser.parse_args()
    for name, expected in PINNED["TOOLS"].items():
        if hashlib.sha256((TOOLS / name).read_bytes()).hexdigest() != expected:
            raise RuntimeError("unexpected extraction tool " + name)
    out = Path(tempfile.mkdtemp(prefix="hayate-kernels-", dir=ROOT / "build"))
    print(f"Extraction and proof logs in {out}", flush=True)
    # Read the templates alongside this version of the import and theorem
    # lists. Extraction can take minutes in a checkout being edited.
    templates = {p.name: p.read_text() for p in PROOFS.glob("*.lean.in")}
    fragments = source_items(args.rust_root)
    parts = ["".join("import " + m + "\n" for m in RUNTIME + PROJECT + ["Mathlib.Data.Nat.Size"])]
    parts += [translate(out, name, src) for name, src in fragments.items()]
    for name in ["common", *(n for n in fragments if n not in {"sparse", "claims", "progress", "squaring", "units", "tuples", "dense", "curves", "transitions", "coordinates", "support", "transforms", "inventory", "keydata", "wireint", "digestbytes", "sexticbytes", "hooks", "monomials", "callbacks", "sponges", "preparation", "comparison", "radices"}),
                 "claims", "progress", "squaring", "units", "tuples", "dense", "curves", "transitions", "coordinates", "support", "shakeio", "transforms", "field", "commands",
                 "whir", "digitconfig", "applications", "series", "sparse", "batchfold", "registry",
                 "jointregistry", "jointinputs", "fieldorder", "wireint", "binary", "serdevisits",
                 "digestbytes", "sexticbytes", "hashwriters",
                 "machine", "publication", "tables", "digests", "workers", "forests", "instances", "headers", "seeds", "replies", "shifts", "terminal", "invariant", "traversal", "outcomes", "pages", "broadcast", "layers", "chains", "packets", "coins", "receipts", "computation", "equations", "assembled", "following", "registered", "admitted", "challenges", "links", "parameterhash", "openinghash", "envelopes", "schedules", "regions", "serialization", "notices", "offsets", "positioned", "addresses", "ordered", "billed", "reciprocals", "delivery", "tickets", "playback", "levels", "counters", "gkr", "products", "registries", "parked", "issuing", "catalog", "registers", "comparisons", "indexes", "closures", "representatives", "evaluation", "assignments", "gatecalls", "projections", "stacked", "profiles", "batched", "digitcalls", "standalone", "radix", "invoked", "invocations", "joint", "closed", "sealed", "filters", "resumed", "windows", "lookups", "prime", "packedturns", "atomic", "subclaims", "trials", "shared", "precision", "encoded", "foldcalls", "examined", "pointcalls", "gatepasses", "known", "early", "extractions", "rotations", "finalcoins", "totals", "metering", "dispatchcost", "allowance", "executions", "archives", "parentparts", "stamps", "gatecoins", "gatemessages", "gatearrays", "initialproducts", "introduced", "cuts", "programs", "scripted", "stagecalls", "registeredrows", "stageindices", "batchanswers", "rootcalls", "rootpositions", "soloanswers", "projectionguards", "liveviews", "mapped", "lanes", "productstages", "factors", "settlements", "funded", "groupcalls", "switchrows", "switchlanes", "endpoints", "endpointinputs", "endpointoutputs", "endpointlinks", "switchbound", "switchroles", "normalization", "outputorder", "statementcalls", "handoffs", "endpointwords", "submissions", "grounded", "keyparts", "assigned", "switched", "maskplan", "gathered", "initialized", "gatefront", "prefixplans", "preparedviews", "sizes", "frontrules", "frontcalls", "frontends", "cycliccalls", "cyclicrows", "cyclicstages", "cycliclink", "monorows", "monocalls", "monolink", "fusedbound", "fusedroles", "fusedparts", "fusedproofs", "spectrum", "prefixcalls", "prefixedinputs", "prefixvalues", "finalrows", "issuedrows", "stagereplies", "gatepayments", "prefixlink", "prefixroles", "prefixparts", "bothproofs", "inspection", "unwritten", "writes", "productwrites", "headerwrites", "childscope", "lookupwrites", "gatewrites", "requestpages", "rolewrites", "rolespans", "transcribed", "pageprojection", "sharedqueries", "productanswers", "lookupanswers", "inputanswers", "fusedanswers", "prefixanswers", "answerbytes", "readback", "firstchecks", "lastchecks", "terminalpage", "bothanswers", "pageorder", "phaseorder", "catalogpages", "catalogroots", "resolvedplans", "materials", "headercontexts", "commitmentrows", "commitmentlists", "headerroots", "columnbytes", "gatewidths", "endpointcolumns", "headermaterial", "headerbytes", "publicfields", "fieldbytes", "statementframes", "statementpages", "parameterpages", "publicread", "bootstrap", "descriptor", "initialframes", "selection", "parameterreceipts", "profilehash", "checkedpages", "postedclaims", "acceptedsource", "sourceclaims", "sourcecharges", "sourcesecurity", "setuprequests", "setupfields", "tablesecurity", "blockframes", "blocksecurity", "typedrecords", "typedoutputs", "typedclaims", "rustresults", "rustsecurity", "profilebasis", "rateinputs", "profilescan", "profileschedules", "profilematrices", "profilefields", "keyinputs", "keyaccess", "publickeys", "keyverifier", "keysecurity", "preparedcalls", "preparedsecurity", "returned", "anysize", "headertags", "adaptivesecurity", "interaction", "programsafety", "reconstruction", "causalsecurity", "messagewriters", "messagefields", "messages", "bincode", "bincodesecurity", "hooks", "linkage", "monomials", "basisbytes", "totalproduct", "totalbasis", "basiscache", "primesample", "sixsample", "samples", "samplelog", "compactkeys", "drawindices", "keypacking", "keysorting", "rankcalls", "hashcalls", "issuance", "channels", "channelsecurity", "assembly", "framing", "digitframes", "groupframes", "functioncalls",
                 "jointcolumns", "jointroster", "jointpublic", "jointstatements", "jointticket", "jointverifier", "jointpublication", "jointrelease", "jointtrial", "jointtyped", "jointprojection", "jointarguments", "jointmemory", "jointmetadata", "jointevaluation", "jointbound", "jointrows", "jointborrow", "jointkeys", "jointdescriptor", "jointgeometry", "jointbundle", "jointconverted", "jointcells", "jointentry", "jointruntime", "jointcapture", "jointstable", "jointraw", "jointencoded", "jointdevice", "jointready", "jointexperiment", "jointmonitor", "jointinstrumented", "jointerasure", "jointhelpers", "jointrefinement", "jointrefined", "jointinspected", "jointpathwise", "jointarrays", "jointaccumulators", "jointheaders", "jointdimensions", "jointderived", "jointmeasured", "jointroles", "jointbyroles", "jointpreflights", "jointmatrices", "jointpayloads", "jointaddress", "jointpacketcells", "jointreferences", "jointbyreference", "jointradix", "jointradixreturns", "jointatcall", "jointbyargument", "jointseed", "jointcounted", "jointbyparents", "jointbyhost", "jointsymbols", "jointservices", "jointbyvalues", "jointreceipt", "jointexposed", "jointcertified", "jointbyreceipt", "jointgkr", "jointgkrtree", "jointgkrtables", "jointgkrread", "jointpackedread", "jointpackedzero", "jointpackedseries", "jointpackeddata", "jointpackedlate", "jointpackedterm", "jointpackedgates", "jointpackedcases", "jointdocument", "jointdocumentcalls", "jointdocumented", "jointbydocuments", "jointscreencalls", "jointscreened", "jointbyscreen", "jointdraws", "jointtickets", "jointplayback", "jointlookup", "jointlookupresult", "jointlookuproles", "jointcatalog", "jointcompared", "jointgateinputs", "jointlookupexec", "jointlookuppulls",
                 "jointgatecell", "jointgatequery", "jointstagecall", "jointstageterminal", "jointsegments", "jointsegmentchecks", "jointbysegments", "jointpackedturns", "jointpackedaccepted", "jointpackedchecked", "jointpackedwalk", "jointpackedweights", "jointpackedfolding", "jointpackedtrials", "jointpackedpoints", "jointpackedcells", "jointpackedlinks", "jointpackedearly", "jointpackedcoordinates", "jointpackedinput", "jointpackedend", "jointpackedextract", "jointpackedhandoff", "jointpackedkey", "jointpackedparts", "jointpackedswitch", "jointpackedissued", "jointpackedmono", "jointpackedcyclic", "jointpackedmonorun", "jointpackedfront", "jointpackedgatecall", "jointpackedfields", "jointpackedfused", "jointpackedprefixfront", "jointpackedstages", "jointpackedprefixstages", "jointpackedprefixrows", "jointpackedfinish", "jointpackedprefixmono", "jointpackedprefixrun", "jointpackedprefix", "jointpackedlookups", "jointpackedplayed", "jointpackedcombined", "jointpackedrouted", "jointpackedcomputed", "jointtreeprints", "jointtreecode", "jointtreeprompts", "jointtreeoutput", "jointplaced", "jointwritten", "jointprimeprints", "jointprimepacket",
                 "jointprimetrials", "jointprimefold", "jointschedule", "jointscheduled", "jointpackedplayback",
                 "jointbyplayback", "jointstreams", "jointinvoked", "jointearlycalls", "jointendcalls",
                 "jointswitchcalls", "jointgatecalls", "jointprefixcalls", "jointmethodcalls", "jointassembled",
                 "jointcalled", "jointbymethods", "jointcapreader", "jointcapguard", "jointbyguard",
                 "jointlimitedpair", "jointlimitedcount", "jointwithin", "jointorderform", "jointorderplaced", "jointinorder", "jointbyorder", "jointfixedfields", "jointfixedstep", "jointoffered", "jointoffervalid", "jointinputuniq", "jointoperandkey", "jointapplystep", "jointnativelayout", "jointsourceliterals", "jointframes", "jointbyframes", "jointreadinput", "jointcallorder", "jointreadback", "jointreadsuccess", "jointfromlog", "jointbylog", "jointrunat", "jointbyrun", "jointportinput", "jointportreview", "jointportlog", "jointbyports", "jointportorigin", "jointportadapt", "jointportwidth", "jointportheader", "jointportversion", "jointportcount", "jointregisterlog", "jointbyregisters", "jointportidentifier", "jointportlengths", "jointbychecks", "jointadapterdata", "jointadapterinputs", "jointadapteroutputs", "jointadapterlaws", "jointadapterrefs", "jointadapterrows", "jointadaptervalid", "jointrootrefs", "jointrootcalls", "jointrootorder", "jointrootframes", "jointrootseen", "jointrootcapture", "jointportproof", "jointportpayload", "jointportstorage", "jointportobligations", "jointbycells", "jointreadrole", "jointschedulefields", "jointschedulearrays", "jointschedulesame", "jointscheduleparse", "jointscheduleload", "jointschedulecheck", "jointschedulehandlers", "jointscheduledread", "jointscheduleactual", "jointschedulefixed", "jointschedulelog", "jointliftquery", "jointcollectorlinks", "jointswitchsource", "jointswitchlisted", "jointrotationsource", "jointrotationlisted", "jointstagelog", "jointstagetable", "jointstageoffset", "jointstoragehandlers", "jointstorageoffset", "jointstorageorigin", "jointportoffset", "jointprofilequery", "jointrotationorigin", "jointreadorder", "jointbyheaderorder", "jointloanhandlers", "jointrootspan", "jointrootgrid", "jointdigestcells", "jointdigitcells", "jointcarrycells", "jointvectorviews", "jointdirectdigests", "jointdigestgroups", "jointbatchdigests", "jointmanifestgroups", "jointmanifestdirect", "jointheaderdigests", "jointrootreceipt", "jointlisteddigests", "jointreadroots", "jointoraclecells", "jointgridmeasure", "jointmeasuredrows", "jointmeasuredwidth", "jointscheduledwidth", "jointlistedwidth", "jointswitchcount", "jointbatchcounts", "jointrotationnumbers", "jointrotationmeasured", "jointbatchsized", "jointdirectrows", "jointdirectsized",
        "jointreadtraces", "jointrecordedroles", "jointcallphases", "jointcallfinishes", "jointlocalcalls", "jointcallsat", "jointbylocal", "jointvisitorsource", "jointwindowat", "jointgatehistory", "jointgateprints", "jointindexedcalls", "jointindexedat", "jointbyindexed", "jointmarkdraws", "jointmarkrounds", "jointmarkpacket", "jointfoldsizes", "jointmarkfold", "jointcompleteproduct", "jointcompleteend", "jointcompletepoints", "jointcompletegate", "jointcompleteswitch", "jointfinalreaders", "jointcompleteprefix", "jointreaderorder", "jointrolebinding", "jointformreaders", "jointfinalwindows", "jointreadersat", "jointbyreaders", "jointreaderinputs", "jointlookupsat", "jointbyinputs", "jointprofilebinding", "jointactionhandlers", "jointactionpadding", "jointactionreads", "jointbyactions", "jointrowtyped", "jointrowhandlers", "jointrowpublished", "jointlinkreads", "jointbylinks", "jointvirtualordinals", "jointsourcemaps", "jointbasisplan", "jointbudgetmethods", "jointbudgetreads", "jointbybudget", "jointwarmup", "jointheadertable", "jointheaderpublished", "jointheaderreads", "jointbyheaders", "jointoperandsize", "jointendpointwords", "jointsubmittedwire", "jointgatedims", "jointgateshapes", "jointtupleloads", "jointbytuples", "jointheaderpacket", "jointheadersetup", "jointstagedfields", "jointbyfields", "jointheaderids", "jointnormalized", "jointbynormal", "jointgatecells", "jointgatevectors", "jointgateroster", "jointgateraw", "jointgateconvert", "jointgateprogram", "jointgateprepared", "jointgatefields", "jointbygatefields", "jointcipherstable", "jointcipherfields", "jointbycipher", "jointtablecells", "jointtablekernel", "jointtablecalls", "jointtablecolumns", "jointinputtableat", "jointinputtables", "jointtablevisit", "jointdigitmatrix", "jointdigitvalues", "jointdigitkernel", "jointdigitentry", "jointdigitproof", "jointdigitservices", "jointdigitobserved", "jointdigitcounts", "jointextractcounts", "jointcountservices", "jointcheckedswitch", "jointswitchuse", "jointswitchwork", "jointswitchreads", "jointbydigits", "jointpointspair", "jointpointsreplay", "jointpointsvalue", "jointpointsframe", "jointquerypoint", "jointqueryhandlers", "jointquerysource", "jointquerychecks", "jointquerylog", "jointqueryuse", "jointquerywork", "jointqueryreads", "jointqueryloads", "jointqueryorder", "jointbyqueries", "jointquerycopies", "jointclaimpairs", "jointclaimcolumns", "jointclaimcells", "jointclaimfixed", "jointclaimread", "jointbuildargs", "jointbuilddirect", "jointbuildgroups", "jointbuildbatch", "jointbuildpoints", "jointregisterdirect", "jointregisterbatch", "jointregisterslot", "jointregisterservices", "jointregisteroutput", "jointregisterrequest", "jointregisterreads", "jointbybuilders", "jointextractsize", "jointextractlength", "jointextractgroups", "jointextractcells", "jointextractbounds", "jointextractends", "jointextractoutput", "jointextractservices", "jointextractoperands", "jointextractmap", "jointextractreads", "jointbyextraction", "jointterminalshape", "jointterminalcells", "jointterminalkernel", "jointterminalfactors", "jointterminalproof", "jointterminalrow", "jointterminalsubmitted", "jointterminalsingle", "jointterminalreplay", "jointterminalend", "jointterminalcellsat", "jointterminalgrid", "jointterminalturns", "jointterminalhandlers", "jointterminalsource", "jointterminallog", "jointterminaloutput", "jointterminalreads", "jointterminalchoice", "jointterminalorder", "jointbyterminals", "jointzerorawshape", "jointzerorawbind", "jointzerorawwrapper", "jointzerorawrows", "jointzerorawgeometry", "jointzerorawequality", "jointzerorawcoins", "jointzerorawfirst", "jointzerorawreturn", "jointzerorawreduce", "jointzerorawclaim", "jointzerorawlane", "jointzerorawoperands", "jointzerorawconsistency", "jointzerorawrounds", "jointzerorawroundbody", "jointzerorawroundloop", "jointzerorawdimensions", "jointzerorawpacked", "jointzerorawcount", "jointzerorawouter", "jointzerorawclaimout", "jointzerorawprefix", "jointzerorawsuffix", "jointzerorawaccepted", "jointzerohandlers", "jointzeroreaders", "jointbyzero", "jointfoldrawcells", "jointfoldrawinput", "jointfoldrawzero", "jointfoldrawbody", "jointfoldrawloop", "jointfoldrawaccepted", "jointfoldrawmemory", "jointweightrawmethod", "jointweightrawbody", "jointweightrawloop", "jointweightrawreplay", "jointweightrawreturned", "jointsharedrawshape", "jointsharedrawverified", "jointsharedrawcolumns", "jointsharedrawregistered", "jointsharedrawcoverage", "jointassemblystages", "jointassemblyfolded", "jointproducthandlers", "jointproductprofile", "jointproductsource", "jointproductvisit", "jointproductaccepted", "jointproductpackets", "jointproductpair", "jointproductreads", "jointbyproducts", "jointdirectrawmemory", "jointdirectrawaccepted", "jointdirectrawcolumns", "jointdirectrawregistered", "jointdirectrawbuilder", "jointdirectrawstages", "jointdirectrawslot", "jointdirectrawreplay", "jointdirecthandlers", "jointdirectvisit", "jointdirectaccepted", "jointdirectpackets", "jointdirectpair", "jointdirectreads", "jointbydirect", "jointgkrrawcells", "jointgkrrawtree", "jointgkrrawseed", "jointgkrrawbegin", "jointgkrrawcubic", "jointgkrrawmoves", "jointgkrrawstep", "jointgkrrawloop", "jointgkrrawaccepted", "jointgkrrawlayer", "jointgkrrawbatch", "jointgkrrawtransition", "jointgkrrawverified", "jointgkrrawhistory", "jointgkrrawlayers", "jointgkrrawcomplete", "jointgkrrawdraw", "jointgkrrawretry", "jointgkrrawrequests", "jointgkrrawpair", "jointgkrrawticket", "jointgkrrawrepeat", "jointgkrrawtables", "jointgkrrawtop", "jointgkrrawproof", "jointgkrrawcaller", "jointgkrrawhandlers", "jointgkrrawentry", "jointgkrrawsize", "jointgkrrawmethods", "jointgkrrawcopy", "jointgkrrawmeasured", "jointgkrrawjobs", "jointgkrrawjobhandlers", "jointgkrrawjobentry", "jointgkrrawflight", "jointgkrrawflightservices", "jointgkrrawprofiles", "jointgkrrawstack", "jointgkrrawaddresses", "jointgkrrawregistry", "jointgkrrawroots", "jointgkrrawsources", "jointgkrrawassembled", "jointgkrrawleafcells", "jointgkrrawleaf", "jointgkrrawcompared", "jointgkrrawleafservices", "jointgkrrawselection", "jointgkrrawselected", "jointgkrrawselectservices", "jointgkrrawretained", "jointgkrrawdelivered", "jointgkrrawwrapped", "jointgkrrawdirectdelivery", "jointgkrrawpartition", "jointgkrrawprojected", "jointgkrrawgrid", "jointgkrrawprojectservices", "jointgkrrawstacktest", "jointgkrrawadmission", "jointgkrrawstackwidth", "jointgkrrawstackdelivered", "jointgkrrawstacksteps", "jointgkrrawpaired", "jointgkrrawstackpair", "jointgkrrawindices", "jointgkrrawshifted", "jointgkrrawordered", "jointgkrrawalias", "jointgkrrawcoverage", "jointgkrrawaliasops", "jointgkrrawaliasmatch",
                 "framechecks", "constructed", "constructedsecurity", "borrowed", "resetplaces", "hashbuffers", "nodebuffers", "framebuffers", "sourcehashes", "stackbuffers", "slotbuffers", "childlookup", "authentication", "callbackhash", "framecontexts", "symbols", "driverresult", "releasesecurity", "everyreturn", "evaluationstep", "iteration", "runningframes", "initialstate", "normalcalls", "requestcost", "runningsecurity", "projectedevaluation", "projectedsecurity", "normalreturns", "normalsoundness", "transcriptstate", "transcriptthread", "transcriptloans", "livestates", "liveengine", "livesamples", "livelinks", "livestart", "starting", "liveapi", "journey", "journeycalls", "liveverification", "instrumentation", "agreements", "challengeagreement", "liveinvocation", "instrumentcalls", "loggedqueries", "loggedlinks", "loggedframes", "loggedsecurity", "readhistories", "purecontinuations", "proofrecords", "compilehistory", "compileframes", "commandreads", "queryresults", "linkresults", "hashresults", "decodecalls", "externalcalls", "frameeffects", "nodearguments", "serializedarguments", "extensionarguments", "tablearguments", "bulkcolumns", "tuplerecovery", "phasearguments", "drawarithmetic", "packetcalls", "invokechildren", "workercalls", "instruct", "localscope", "executeblock", "exits", "blockloops", "invokeframe", "refinecalls", "refineframes", "finitecalls", "executereturn", "runtimesecurity", "unloggedwrites", "primesuccess", "scalarsuccess", "bytesuccess", "borrowresult", "joinresult", "ordinarymethods", "methodresult", "opened", "methoddispatch", "spongecalls", "receiverinputs", "foreignresult", "sourceobservations", "sourcesimulation", "sourcetargets", "nativejobs", "nativeactions", "nativeinstructions", "nativesequences", "nativebranches", "nativeexits", "nativepaths", "localoperands", "localvotes", "localblocks", "localroutes", "pollresults", "nativeframes", "ordinaryacceptance", "ordinarysecurity", "localcontracts", "contractpaths", "contracttree", "labeltransfer", "requestprofile", "receiversegments", "segmentpaths", "frameproperties", "digestreturns", "messageoperands", "merklearguments", "serializedupdates", "localexecution", "taggedowners", "ownereffects", "ownersegments", "hashseparation", "immediatecalls", "calleearguments", "typedleaves", "extensioncallback", "localroutines", "callcontracts", "encodedheaders", "locatedsites", "tupleoperands", "hashinputs", "tableheaders", "domainseparation", "phaseoperands", "primitivecalls", "drawlinks", "coinlimits", "builderoutputs", "gateoperands", "shapelimits", "parametersizes", "widthroutes", "drawwidths", "localguarantee", "callervectors", "stackinputs", "openslices", "stackcorrespondence", "predecessors", "looppaths", "gateexits", "localvectors", "visitorcode", "visitvectors", "rowreplay", "gatereplay", "slotpositions", "slotreplay", "slotoperands", "errorexits", "roundoperands", "roundreplay", "roundexecution", "ranges", "visitorchecks", "callrefinement", "sourceprocedures", "sparseprocedure", "sampleprocedure", "sampleoperands", "proceduretable", "eventbudget", "callmovements", "activereturns", "callreceipts", "matrixprocedure", "matrixreceipts", "tauprocedure", "taureceipts", "scalardraws", "treeprocedure", "treereceipts", "returnorder", "nestedfacts", "localsteps", "contextreturns", "looprefinement", "contextoperands", "contextinputs", "contextlookup", "registryprocedures", "registryreturns", "loopsimulation", "binderinputs", "bindercalls", "binderloop", "issueprocedure", "demand", "suspension", "callbacktables", "finitereplay", "branchqueries", "treeprogram", "parentarguments", "nodereplies", "multiproofcalls", "arbitrarychildren", "openingqueries", "openprogram", "openingdomain", "openoperands", "openingvisits", "openingreplies", "extverification", "issuedreads", "nestedreads", "fixedreceipts", "hashpackets", "straightsuffix", "booleanpath", "rootguards", "directroot", "rootclosures", "rootencoding", "roothelpers", "rootoperands", "rootlookup", "rootvectors", "rootprocedure", "tablepackets", "tabledispatch", "tablehashes", "leafinputs", "leaflookup", "leafreplay", "leafprocedure", "workerselection", "workerarguments", "workerproof", "workerprocedure", "trailsteps", "traildraws", "trailcalls", "feedbackqueue", "quadraticloop", "pointloop", "sumencoding", "roundorder", "roundfeedback", "roundvisits", "whirrounds", "pointinputs", "pointchallenge", "pointvisits", "pointprocedure", "tuplesuffix", "tupleorder", "tuplelog", "drawprocedure", "repeatinputs", "repeatstep", "repeatloop", "repeatprocedure", "ticketinputs", "ticketstep", "ticketloop", "topprocedure", "cubicinputs", "cubiclogs", "cubicsuffix", "cubicprocedure", "layerinputs", "layerpackets", "layerformula", "layerdetails", "layerexecution", "layerreads", "levelsinputs", "levelsloop", "levelsprocedure", "atomicflag", "atomicpaths", "visitfacts", "visitreceipts", "visitsequence", "atomicvectors", "atomicreceipts", "packedbytes", "bindcodes", "bindlogs", "reductioncode", "firstreduction", "packedsuffix", "packedorder", "packedtrace", "packedloop", "roundswrapper", "roundsinputs", "roundsverified", "zerorounds", "reducedclaim", "zerocomposition", "zeroprocedure", "sharedinputs", "sharedchecks", "sourcecoverage", "localarithmetic", "ordinarycalls", "ordinaryjobs", "ordinaryinstructions", "ordinaryblocks", "returnobservations", "ordinaryreturns", "ordinarybounds", "methodinputs", "returnpaths", "returnresolution", "resulttransfer", "profileoperands", "profileroutes", "resultindependence", "controlsource", "controlbounds", "weightfallback", "weightconfig", "weightroutes", "weightschedules", "weightdispatch", "weightpoints", "weightchange", "weightcache", "controlreturns", "servicebounds", "taginstructions", "tagpaths", "tagtrees", "operandframes", "tagcontrols", "erasedreturns", "erasedbounds", "indexedpaths", "indexedworkers", "indexedoperands", "indexedtrees", "indexedequivalence", "indexedrecords", "indexedbounds", "callbackresults", "instructionneeds", "directpaths", "directguards", "directtrees", "directcode", "directreturns", "directbounds", "externallinkage", "librarycoverage", "librarycomparison", "libraryoperations", "librarysteps", "helperpaths", "helperdispatch", "callclassification", "classifiedcalls", "releaseactions", "releaseupdates", "releasestatements", "releasedrops", "releasebranches", "releaseblocks", "releasetrees", "releasereturns", "releasebounds", "scalarpositions", "scalarcode", "assertionsteps", "scalarprefix", "scalaraccess", "scalarchildren", "scalarwrites", "checkedblocks", "checkedtrees", "checkedreturns", "checkedbounds", "replaymemory", "replaycallbacks", "replayactions", "replaybranches", "replayhop", "replayroute", "replayrestore", "replaycode", "replaymatches", "replayblocks", "replaytrees", "replayrecord", "replaystores", "replaybounds", "traceblocks", "tracetrees", "tracereturns", "liveinputs", "liveoperands", "liveactions", "liveexits", "livetrees", "livereturns", "liveclasses", "livebounds", "livesupply", "livepositions", "liveinventory", "ullbcinputs", "ullbcprogram", "ullbcwrite", "ullbcinvoke", "ullbcexecute", "ullbcexit", "ullbcblocks", "ullbcframes", "ullbccoverage", "ullbcsecurity", "privatesteps", "privateroute", "privatestate", "privatereplay", "privateops", "privatebody", "privateexit", "privateblocks", "privateframes", "privatecoverage", "privatesecurity", "fallibleinputs", "fallibleops", "fallibleblocks", "fallibleframes", "falliblesecurity", "heapcomputer", "heapsteps", "heapreplay", "heapwords", "heapagreement", "heapreturns", "heapentry", "heapsecurity", "rawrecords", "rawobserver", "rawinspection", "rawedges", "rawchecks", "rawblocks", "rawcalls", "rawaccepted", "rawsecurity", "publicentry", "publicgate", "publicdriver", "publiccallee", "publicops", "publicarguments", "publicpaths", "publicsteps", "publicbranch", "publicframes", "publicsimulation", "publicreturns", "publicsecurity", "librarychildren", "librarybranches", "librarylayouts", "libraryscope", "linkedframe", "linkedentry", "linkedreturns", "linkedsecurity", "linkedevent", "proofwords", "proofstorage", "proofslots", "proofevent", "proofcorrect", "statementwires", "statementrows", "statementcells", "statementslices", "statementdata", "statementinputs", "statementevent", "keyfields", "keyinjective", "profilememory", "descriptormemory", "schedulememory", "bundlememory", "preparedmemory", "argumentmemory", "keyevent", "globalframes", "globalreturn", "sourceentry", "handlerblocks", "handlerreturn", "handlercontrol", "handlerneeds", "handlerdata", "handlerstep", "handlerbody", "handlerfold", "handlertrailer", "handlerboundary", "handlerrules", "handlerlift", "handlerprivate", "handlerlink", "handlerusage", "handlersecurity", "stacktables", "stacklayout", "stackchoice", "stackviews", "stackreceipts", "stackleafkeys", "stackleafloop", "stackleafdata", "stackleafrows", "stackblockinput", "stackforwardinput", "stackfixedinput", "stackserialize", "stackfixedcodec", "stackfixedread", "stackfixedcolumns", "stackfixedround", "stackfixedtransfer", "stacknodeinput", "stacknodereader", "stackparameterdata", "stackparameterfields", "stackparameterread", "stackparameterresults", "stackcontextinput", "stackcontextread", "stackengine", "stackrosterbytes", "stackmanifestbytes", "stackuniformbytes", "stackgeometrybytes", "stackusedbytes", "stackkeybytes", "stackframes", "stackblockbytes", "stackopenbytes", "stackopenview", "stackcontextresult", "stackmatrixresult", "stackvirtualinput", "stackslotinput", "stackrosterinput", "stackrosterchild", "stackmanifestinput", "stackuniforminput", "stackgeometryinput", "stackusedinput", "stackkeyinput", "stackoperands", "stackprocedures", "stackarguments", "stackmeaning", "stackpoll", "stackguards", "stackreports", "stackbatches", "stackjobs", "stackclosure", "stacktickets", "stackcounts", "stackparallel", "stackbody", "stackunit", "stackdispatch", "stackedges", "stackgroup", "stackroutes", "stackselection", "stackbounds", "stackmodel", "stackwords", "stacktests", "stackfields", "stackboundary", "stackwrites", "stackdecoded", "stackchildren", "stackleaftrace", "stackleafwrites", "stackleafmodel", "stackleafscalar", "stackleafalign", "stackleafcursor", "stackleaftests", "stackleafregisters", "stackleafargs", "stackleafedges", "stackleafevents", "stackleafcalls", "stackforwardmodel", "stackforwardbranches", "stackcontextecho", "stackforwardedges", "stackforwardmarkers", "stackforwardexternal", "stackforwardregisters", "stackforwardtable", "stackforwardcolumns", "stackforwardextension", "stackforwardclosures", "stackcontextcells", "stackcontextsource", "stackcontextbridge", "stackforwardoperands", "stackforwardcalls", "stackfixedwords", "stackfixedstate", "stackfixedslice", "stackfixedtags", "stackfixedargs", "stackfixedhash", "stackfixedreply", "stackfixedvisits", "stackfixedrules", "stacknodewords", "stacknodeedges", "stacknodereports", "stacknodepackets", "stacknodeactions", "stacknodevisits", "stacknoderules", "stackpathview", "stackpatharith", "stackpathvalidate", "stackpathzip", "stackpathanswers", "stackpathdemand", "stackpathrows", "stackpathput", "stackpathjoin", "stackpathlone", "stackpathinner", "stackpathlayer", "stackpathlayers", "stackpathcheck", "stackpathformula", "stackpathword", "stackpathoffers", "stackpathvalues", "stackpathqueries", "stackpathedges", "stackpathboundary", "stackpathassignment", "stackpathreturn", "stackpathnode", "stackpathdecoded", "stackpathcalls", "stackpathhashes", "stackpathvoted", "stackpathcache", "stackparamwords", "stackparamtransfer", "stackparamstate", "stackparamtagstep", "stackparamtags", "stackparamarguments", "stackparamsend", "stackparamhash", "stackparamreply", "stackparamsent", "stackparamvisits", "stackparamrules", "stackmatrixoperands", "stackmatrixstate", "stackmatrixedges", "stackmatrixwords", "stackmatrixexternal", "stackmatrixcalls", "stackbindmodel", "stackbindtests", "stackbindstate", "stackbindagreement", "stackbindedges", "stackbindevents", "stackbindtuples", "stackbindreferences", "stackbindrelay", "stackbindclosures", "stackbindplain", "stackbindcalls", "stackbindbytes", "stackbindinner", "stackbindvalue", "stackbindslots", "stackbindreturned", "stackrootbatch", "stackrootreal", "stackrootfacts", "stackrootloop", "stackrootreplay", "stackrootsverified", "stackrootargs", "stackrootreader", "stackrootrecord", "stackrootswords", "stackrootsmodel", "stackrootsscalar", "stackrootsbound", "stackrootsready", "stackrootsregisters", "stackrootsflow", "stackrootsagree", "stackrootsstate", "stackrootsedge", "stackrootsevents", "stackrootsdone", "stackrootsargs", "stackrootsinner", "stackrootscalls", "stackbulkbase", "stackbulkslot", "stackbulkwords", "stackbulkcodec", "stackbulkpacket", "stackbulkoperands", "stackbulkapply", "stackbulkmodel", "stackbulkscalar", "stackbulkregisters", "stackbulkstage", "stackbulkstate", "stackbulkchild", "stackbulkprivate", "stackbulkreply", "stackbulkvisits", "stackbulkrules", "stackopencert", "stackopenloop", "stackopenresult", "stackschedule", "stackopenplan", "stackopenschedule", "stackopenask", "stackopenwords", "stackopenmodel", "stackopenlengths", "stackopentests", "stackopencursor", "stackopensaved", "stackopenready", "stackopenstate", "stackopenedges", "stackopenleafargs", "stackopencheckargs", "stackopendecode", "stackopenmarshal", "stackopenexternal", "stackopenprivate", "stackvirtualwords", "stackvirtualstate", "stackvirtualput", "stackvirtuallabel", "stackvirtualedges", "stackvirtualprivate", "stackvirtualpackets", "stackvirtualactions", "stackvirtualhistory", "stackvirtualreports", "stackvirtualreturn", "stackvirtualvisits", "stackvirtualrules", "stackslotwords", "stackslotlabel", "stackslothistory", "stackslotstate", "stackslotput", "stackslotedges", "stackslotprivate", "stackslotsupply", "stackslotpackets", "stackslotactions", "stackslotreturn", "stackslotvisits", "stackslotrules", "stackrosterloop", "stackrosterreader", "stackrostercompute", "stackrosterhistory", "stackrosterwords", "stackrosterflag", "stackrosterstate", "stackrosterput", "stackrosteredges", "stackrostersupply", "stackrostertyped", "stackrostercalls", "stackrosterrules", "stackmanifestprefix", "stackmanifestguards", "stackmanifestfields", "stackmanifestseries", "stackmanifeststate", "stackmanifestfeed", "stackmanifestedges", "stackmanifestcalls", "stackmanifestrules", "stackuniformwords", "stackuniformflag", "stackuniformstate", "stackuniformbase", "stackuniformrole2", "stackuniformswitch", "stackuniformbounds", "stackuniformrole0", "stackuniformput", "stackuniformprefix", "stackuniformedges", "stackuniformsites", "stackuniformsupply", "stackuniformtyped", "stackuniformcalls", "stackuniformrules", "stackuniformprofile", "stackgeometrywords", "stackgeometrylast", "stackgeometrywritten", "stackgeometrystate", "stackgeometrybase", "stackgeometrychecks", "stackgeometryupdate", "stackgeometryswitch", "stackgeometryput", "stackgeometryedges", "stackgeometrysites", "stackgeometrysupply", "stackgeometrytyped", "stackgeometrycalls", "stackgeometryrules", "stackgeometryprofile", "stackusedcanonical", "stackusedconsistent", "stackusedrepresentative", "stackusedrouted", "stackusediteration", "stackusedloop", "stackusedparams", "stackusedreader", "stackusedwords", "stackusedlast", "stackusedunpack", "stackusedwritten", "stackusedstate", "stackusedbase", "stackusedchecks", "stackusedupdate", "stackusedhistory", "stackusedswitch", "stackusededges", "stackusedsupply", "stackusedtyped", "stackusedcalls", "stackusedrules", "stackkeywords", "stackkeywritten", "stackkeystate", "stackkeybase", "stackkeyrotation", "stackkeyswitching", "stackkeyupdate", "stackkeyedges", "stackkeyhelper", "stackkeysites", "stackkeysupply", "stackkeytyped", "stackkeycalls", "stackkeyreports", "stackkeyrules", "stacklaws", "stackisolated", "stackrecorded", "stackclosed", "stackpathgroup", "stackallgroups", "stackblockchildren", "stackblockhash", "stackrowframes", "stackrowchecks", "stackgroupdata", "stackgrouprows", "stacktablechecked", "stacktableoracle", "stackreplaytable", "stackgroupexec", "stacktableexec", "stackparamclosed", "stackcontextclosed", "stackmatrixclosed", "stackbindclosed", "stackrootsclosed", "stackbulkclosed", "stackopenclosed", "stackvirtualclosed", "stackslotclosed", "stackrosterclosed", "stackmanifestclosed", "stackuniformclosed", "stackgeometryclosed", "stackusedclosed", "stackkeyclosed", "stackentry", "stackusage", "stacksecurity"]:
        proof = templates[name.capitalize() + ".lean.in"]
        if name == "serdevisits":
            encoding = runpy.run_path(str(ROOT / "scripts/hayate_rust/encoding.py"))
            expanded = out / "expanded"
            expanded.mkdir()
            encoding["expand"](args.rust_root.resolve(), expanded, ROOT / "build/hayate-encoding-target")
            visits = encoding["generated"](expanded)
            marker = "-- Insert checked Serde visits"
            if proof.count(marker) != 1:
                raise RuntimeError("review proof of parameter encoders")
            proof = proof.replace(marker, visits)
        if name == "wireint":
            directory = PROOFS.parent / "calibrated-statement"
            endian = (directory / "LittleEndianBytesProof.lean.in").read_text()
            integer = (directory / "ParentVarintProof.lean.in").read_text()
            integer = integer.split("private theorem slice_length_fits", 1)[0].strip()
            integer = integer.replace("parent_varint", "wireint").replace(
                "Parent_varintWriter", "WireintWriter")
            proof = endian + "\n" + integer + "\n\nend wireint\n" + proof
        if name == "support":
            # Recheck common proofs against the current extraction, including
            # the Rust mapping function and both validating table scans.
            def common(key, file, start="", stop="", suffix=""):
                src = (PROOFS.parent / ("calibrated-statement/Lift" + file + "Proof.lean.in")).read_text()
                anchor = "-- Include the common " + key + " proof"
                if proof.count(anchor) != 1 or (start and src.count(start) != 1) or (
                        stop and src.count(stop) != 1):
                    raise RuntimeError("Review shared " + key + " proof")
                part = src[src.index(start) if start else 0:src.index(stop) if stop else len(src)]
                part = re.sub(r"^#print .*$", "", part, flags=re.M).strip()
                part = part.replace("lift_budget.RowCopy", "RowCopy").replace("lift_budget.RowMap", "RowMap")
                if key == "positions":
                    part = part.replace("namespace lift_budget", "namespace Positions")
                return proof.replace(anchor, part + "\n" + suffix)
            proof = common("row-copy", "Copy", stop="def Assigned", suffix="end RowCopy")
            proof = common("positions", "Positions", stop="namespace ValidRow", suffix="end Positions")
            proof = common("coverage", "Map")
            proof = common("mapping", "Budget", "section Canonical", "#print axioms map_success",
                           suffix="end Canonical")
        if name == "sampler":
            proof = sampler_proof(out) + proof
        if re.search(r"\b(axiom|opaque|sorry|sorryAx|admit|native_decide|unsafe)\b", proof):
            raise RuntimeError("unexpected proof placeholder in " + name)
        parts.append(proof)
    checked = out / "Checked.lean"
    checked.write_text("\n".join(parts))
    runtime = args.backend_lib or prepare_backend(args.backend, out)
    print(f"Checking with runtime {runtime}", flush=True)
    run([ROOT / "scripts/in-container", "bash", "-euc",
         'export LEAN_NUM_THREADS=6; lib=$1; proof=$2; shift 2; lake build "$@"; '
         'project=$(lake env printenv LEAN_PATH); '
         # The generated release is one module. Both the main Lean process
         # and its elaboration threads traverse the full dependency chain.
         'ulimit -Ss 262144 || ulimit -Ss hard; '
         'LEAN_PATH="$lib:$project" lean -j6 -s262144 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false "$proof"',
         "_", mounted(runtime), mounted(checked), *PROJECT], out / "lean.log")
    log = (out / "lean.log").read_text()
    check_axioms(log)
    print("\n".join(line for line in log.splitlines() if "axioms" in line))


if __name__ == "__main__":
    main()
