module
public import FormalProof4FHE.HasteBoots.HayateRustSource.Blocks
public import FormalProof4FHE.HasteBoots.HayateRustComparators

@[expose] public section
-- Generated from normal call sites by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource
set_option maxRecDepth 60000
set_option maxHeartbeats 24000000

theorem v16.comparisons : HayateRustComparators.valid v16.blocks = true :=
  by decide +kernel
theorem batch16.comparisons : HayateRustComparators.valid batch16.blocks = true :=
  by decide +kernel
theorem wired.comparisons : HayateRustComparators.valid wired.blocks = true :=
  by decide +kernel
theorem v17.comparisons : HayateRustComparators.valid v17.blocks = true :=
  by decide +kernel
theorem general.comparisons : HayateRustComparators.valid general.blocks = true :=
  by decide +kernel
theorem direct.comparisons : HayateRustComparators.valid direct.blocks = true :=
  by decide +kernel
theorem fused.comparisons : HayateRustComparators.valid fused.blocks = true :=
  by decide +kernel
theorem prefixed.comparisons : HayateRustComparators.valid prefixed.blocks = true :=
  by decide +kernel
theorem hadamard.comparisons : HayateRustComparators.valid hadamard.blocks = true :=
  by decide +kernel
theorem relation.comparisons : HayateRustComparators.valid relation.blocks = true :=
  by decide +kernel
theorem accumulator.comparisons : HayateRustComparators.valid accumulator.blocks = true :=
  by decide +kernel
theorem monomial.comparisons : HayateRustComparators.valid monomial.blocks = true :=
  by decide +kernel
theorem prefixMono.comparisons : HayateRustComparators.valid prefixMono.blocks = true :=
  by decide +kernel
theorem pair.comparisons : HayateRustComparators.valid pair.blocks = true :=
  by decide +kernel
theorem batchPair.comparisons : HayateRustComparators.valid batchPair.blocks = true :=
  by decide +kernel
theorem single.comparisons : HayateRustComparators.valid single.blocks = true :=
  by decide +kernel
theorem batchSingle.comparisons : HayateRustComparators.valid batchSingle.blocks = true :=
  by decide +kernel
theorem handoff.comparisons : HayateRustComparators.valid handoff.blocks = true :=
  by decide +kernel
theorem handoffs.comparisons : HayateRustComparators.valid handoffs.blocks = true :=
  by decide +kernel
theorem key.comparisons : HayateRustComparators.valid key.blocks = true :=
  by decide +kernel
theorem keyBatch.comparisons : HayateRustComparators.valid keyBatch.blocks = true :=
  by decide +kernel
theorem lookup.comparisons : HayateRustComparators.valid lookup.blocks = true :=
  by decide +kernel
theorem stacked.comparisons : HayateRustComparators.valid stacked.blocks = true :=
  by decide +kernel
theorem algebra.comparisons : HayateRustComparators.valid algebra.blocks = true :=
  by decide +kernel
theorem stackedAlgebra.comparisons : HayateRustComparators.valid stackedAlgebra.blocks = true :=
  by decide +kernel
theorem zero.comparisons : HayateRustComparators.valid zero.blocks = true :=
  by decide +kernel
theorem packedRounds.comparisons : HayateRustComparators.valid packedRounds.blocks = true :=
  by decide +kernel
theorem packedVisits.comparisons : HayateRustComparators.valid packedVisits.blocks = true :=
  by decide +kernel
theorem round.comparisons : HayateRustComparators.valid round.blocks = true :=
  by decide +kernel
theorem zeroRounds.comparisons : HayateRustComparators.valid zeroRounds.blocks = true :=
  by decide +kernel
theorem checks.comparisons : HayateRustComparators.valid checks.blocks = true :=
  by decide +kernel
theorem batchFold.comparisons : HayateRustComparators.valid batchFold.blocks = true :=
  by decide +kernel
theorem batchFoldPlain.comparisons : HayateRustComparators.valid batchFoldPlain.blocks = true :=
  by decide +kernel
theorem lift.comparisons : HayateRustComparators.valid lift.blocks = true :=
  by decide +kernel
theorem plain.comparisons : HayateRustComparators.valid plain.blocks = true :=
  by decide +kernel
theorem liftChecks.comparisons : HayateRustComparators.valid liftChecks.blocks = true :=
  by decide +kernel
theorem plainChecks.comparisons : HayateRustComparators.valid plainChecks.blocks = true :=
  by decide +kernel
theorem liftOutsideFold.comparisons : HayateRustComparators.valid liftOutsideFold.blocks = true :=
  by decide +kernel
theorem plainOutsideFold.comparisons : HayateRustComparators.valid plainOutsideFold.blocks = true :=
  by decide +kernel
theorem liftChecksOutsideFold.comparisons : HayateRustComparators.valid liftChecksOutsideFold.blocks = true :=
  by decide +kernel
theorem plainChecksOutsideFold.comparisons : HayateRustComparators.valid plainChecksOutsideFold.blocks = true :=
  by decide +kernel
theorem plainEntry.comparisons : HayateRustComparators.valid plainEntry.blocks = true :=
  by decide +kernel
theorem liftEntry.comparisons : HayateRustComparators.valid liftEntry.blocks = true :=
  by decide +kernel
theorem dispatch.comparisons : HayateRustComparators.valid dispatch.blocks = true :=
  by decide +kernel
theorem plainEntryTrait.comparisons : HayateRustComparators.valid plainEntryTrait.blocks = true :=
  by decide +kernel
theorem liftEntryTrait.comparisons : HayateRustComparators.valid liftEntryTrait.blocks = true :=
  by decide +kernel
theorem callDirect.comparisons : HayateRustComparators.valid callDirect.blocks = true :=
  by decide +kernel
theorem callBatch.comparisons : HayateRustComparators.valid callBatch.blocks = true :=
  by decide +kernel
theorem callPrefix.comparisons : HayateRustComparators.valid callPrefix.blocks = true :=
  by decide +kernel
theorem callWired.comparisons : HayateRustComparators.valid callWired.blocks = true :=
  by decide +kernel
theorem plainStep.comparisons : HayateRustComparators.valid plainStep.blocks = true :=
  by decide +kernel
theorem liftStep.comparisons : HayateRustComparators.valid liftStep.blocks = true :=
  by decide +kernel
theorem beep.comparisons : HayateRustComparators.valid beep.blocks = true :=
  by decide +kernel
theorem liftStepOutsideFold.comparisons : HayateRustComparators.valid liftStepOutsideFold.blocks = true :=
  by decide +kernel
theorem plainStepOutsideFold.comparisons : HayateRustComparators.valid plainStepOutsideFold.blocks = true :=
  by decide +kernel
theorem profileHash.comparisons : HayateRustComparators.valid profileHash.blocks = true :=
  by decide +kernel
theorem trustedParent.comparisons : HayateRustComparators.valid trustedParent.blocks = true :=
  by decide +kernel
theorem helper2.comparisons : HayateRustComparators.valid helper2.blocks = true :=
  by decide +kernel
theorem helper3.comparisons : HayateRustComparators.valid helper3.blocks = true :=
  by decide +kernel
theorem parentContexts.comparisons : HayateRustComparators.valid parentContexts.blocks = true :=
  by decide +kernel
theorem mainOracles.comparisons : HayateRustComparators.valid mainOracles.blocks = true :=
  by decide +kernel
theorem taus.comparisons : HayateRustComparators.valid taus.blocks = true :=
  by decide +kernel
theorem rotationLoop.comparisons : HayateRustComparators.valid rotationLoop.blocks = true :=
  by decide +kernel
theorem matrixContext.comparisons : HayateRustComparators.valid matrixContext.blocks = true :=
  by decide +kernel
theorem helper9.comparisons : HayateRustComparators.valid helper9.blocks = true :=
  by decide +kernel
theorem paramContexts.comparisons : HayateRustComparators.valid paramContexts.blocks = true :=
  by decide +kernel
theorem virtualBind.comparisons : HayateRustComparators.valid virtualBind.blocks = true :=
  by decide +kernel
theorem accBind.comparisons : HayateRustComparators.valid accBind.blocks = true :=
  by decide +kernel
theorem helper13.comparisons : HayateRustComparators.valid helper13.blocks = true :=
  by decide +kernel
theorem rotationStep.comparisons : HayateRustComparators.valid rotationStep.blocks = true :=
  by decide +kernel
theorem matrixPoint.comparisons : HayateRustComparators.valid matrixPoint.blocks = true :=
  by decide +kernel
theorem matrixDigest.comparisons : HayateRustComparators.valid matrixDigest.blocks = true :=
  by decide +kernel
theorem helper17.comparisons : HayateRustComparators.valid helper17.blocks = true :=
  by decide +kernel
theorem helper18.comparisons : HayateRustComparators.valid helper18.blocks = true :=
  by decide +kernel
theorem helper19.comparisons : HayateRustComparators.valid helper19.blocks = true :=
  by decide +kernel
theorem helper20.comparisons : HayateRustComparators.valid helper20.blocks = true :=
  by decide +kernel
theorem helper21.comparisons : HayateRustComparators.valid helper21.blocks = true :=
  by decide +kernel
theorem helper22.comparisons : HayateRustComparators.valid helper22.blocks = true :=
  by decide +kernel
theorem inputBind.comparisons : HayateRustComparators.valid inputBind.blocks = true :=
  by decide +kernel
theorem knownPoint.comparisons : HayateRustComparators.valid knownPoint.blocks = true :=
  by decide +kernel
theorem switchOracles.comparisons : HayateRustComparators.valid switchOracles.blocks = true :=
  by decide +kernel
theorem stackDigest.comparisons : HayateRustComparators.valid stackDigest.blocks = true :=
  by decide +kernel
theorem slotDigests.comparisons : HayateRustComparators.valid slotDigests.blocks = true :=
  by decide +kernel
theorem helper28.comparisons : HayateRustComparators.valid helper28.blocks = true :=
  by decide +kernel
theorem knownLoop.comparisons : HayateRustComparators.valid knownLoop.blocks = true :=
  by decide +kernel
theorem extractLoop.comparisons : HayateRustComparators.valid extractLoop.blocks = true :=
  by decide +kernel
theorem directPreflight.comparisons : HayateRustComparators.valid directPreflight.blocks = true :=
  by decide +kernel
theorem multChild.comparisons : HayateRustComparators.valid multChild.blocks = true :=
  by decide +kernel
theorem topProducts.comparisons : HayateRustComparators.valid topProducts.blocks = true :=
  by decide +kernel
theorem startProducts.comparisons : HayateRustComparators.valid startProducts.blocks = true :=
  by decide +kernel
theorem productLayers.comparisons : HayateRustComparators.valid productLayers.blocks = true :=
  by decide +kernel
theorem lookupFinish.comparisons : HayateRustComparators.valid lookupFinish.blocks = true :=
  by decide +kernel
theorem directUsed.comparisons : HayateRustComparators.valid directUsed.blocks = true :=
  by decide +kernel
theorem helper38.comparisons : HayateRustComparators.valid helper38.blocks = true :=
  by decide +kernel
theorem helper39.comparisons : HayateRustComparators.valid helper39.blocks = true :=
  by decide +kernel
theorem helper40.comparisons : HayateRustComparators.valid helper40.blocks = true :=
  by decide +kernel
theorem beginDeferred.comparisons : HayateRustComparators.valid beginDeferred.blocks = true :=
  by decide +kernel
theorem plainGamma.comparisons : HayateRustComparators.valid plainGamma.blocks = true :=
  by decide +kernel
theorem liftGamma.comparisons : HayateRustComparators.valid liftGamma.blocks = true :=
  by decide +kernel
theorem helper44.comparisons : HayateRustComparators.valid helper44.blocks = true :=
  by decide +kernel
theorem helper45.comparisons : HayateRustComparators.valid helper45.blocks = true :=
  by decide +kernel
theorem stackedPreflight.comparisons : HayateRustComparators.valid stackedPreflight.blocks = true :=
  by decide +kernel
theorem stackedUsed.comparisons : HayateRustComparators.valid stackedUsed.blocks = true :=
  by decide +kernel
theorem knownStep.comparisons : HayateRustComparators.valid knownStep.blocks = true :=
  by decide +kernel
theorem extractStep.comparisons : HayateRustComparators.valid extractStep.blocks = true :=
  by decide +kernel
theorem directIssue.comparisons : HayateRustComparators.valid directIssue.blocks = true :=
  by decide +kernel
theorem lookupChild.comparisons : HayateRustComparators.valid lookupChild.blocks = true :=
  by decide +kernel
theorem repeatProducts.comparisons : HayateRustComparators.valid repeatProducts.blocks = true :=
  by decide +kernel
theorem productLayer.comparisons : HayateRustComparators.valid productLayer.blocks = true :=
  by decide +kernel
theorem helper54.comparisons : HayateRustComparators.valid helper54.blocks = true :=
  by decide +kernel
theorem helper55.comparisons : HayateRustComparators.valid helper55.blocks = true :=
  by decide +kernel
theorem variablePoint.comparisons : HayateRustComparators.valid variablePoint.blocks = true :=
  by decide +kernel
theorem stageWeights.comparisons : HayateRustComparators.valid stageWeights.blocks = true :=
  by decide +kernel
theorem helper58.comparisons : HayateRustComparators.valid helper58.blocks = true :=
  by decide +kernel
theorem helper59.comparisons : HayateRustComparators.valid helper59.blocks = true :=
  by decide +kernel
theorem stackedIssue.comparisons : HayateRustComparators.valid stackedIssue.blocks = true :=
  by decide +kernel
theorem directBind.comparisons : HayateRustComparators.valid directBind.blocks = true :=
  by decide +kernel
theorem tupleDraw.comparisons : HayateRustComparators.valid tupleDraw.blocks = true :=
  by decide +kernel
theorem productCubics.comparisons : HayateRustComparators.valid productCubics.blocks = true :=
  by decide +kernel
theorem plainCube.comparisons : HayateRustComparators.valid plainCube.blocks = true :=
  by decide +kernel
theorem variableStep.comparisons : HayateRustComparators.valid variableStep.blocks = true :=
  by decide +kernel
theorem liftCube.comparisons : HayateRustComparators.valid liftCube.blocks = true :=
  by decide +kernel
theorem hiddenCube.comparisons : HayateRustComparators.valid hiddenCube.blocks = true :=
  by decide +kernel
theorem plainContext.comparisons : HayateRustComparators.valid plainContext.blocks = true :=
  by decide +kernel
theorem helper69.comparisons : HayateRustComparators.valid helper69.blocks = true :=
  by decide +kernel
theorem helper70.comparisons : HayateRustComparators.valid helper70.blocks = true :=
  by decide +kernel
theorem commitRoots.comparisons : HayateRustComparators.valid commitRoots.blocks = true :=
  by decide +kernel
theorem quadraticSteps.comparisons : HayateRustComparators.valid quadraticSteps.blocks = true :=
  by decide +kernel
theorem helper73.comparisons : HayateRustComparators.valid helper73.blocks = true :=
  by decide +kernel
theorem proofOfWork.comparisons : HayateRustComparators.valid proofOfWork.blocks = true :=
  by decide +kernel
theorem indices.comparisons : HayateRustComparators.valid indices.blocks = true :=
  by decide +kernel
theorem extensionPath.comparisons : HayateRustComparators.valid extensionPath.blocks = true :=
  by decide +kernel
theorem tablePaths.comparisons : HayateRustComparators.valid tablePaths.blocks = true :=
  by decide +kernel
theorem liftContext.comparisons : HayateRustComparators.valid liftContext.blocks = true :=
  by decide +kernel
theorem extensionCoin.comparisons : HayateRustComparators.valid extensionCoin.blocks = true :=
  by decide +kernel
theorem drawRows.comparisons : HayateRustComparators.valid drawRows.blocks = true :=
  by decide +kernel
theorem helper81.comparisons : HayateRustComparators.valid helper81.blocks = true :=
  by decide +kernel
theorem multiPath.comparisons : HayateRustComparators.valid multiPath.blocks = true :=
  by decide +kernel
theorem helper83.comparisons : HayateRustComparators.valid helper83.blocks = true :=
  by decide +kernel
theorem stackedBind.comparisons : HayateRustComparators.valid stackedBind.blocks = true :=
  by decide +kernel
theorem helper85.comparisons : HayateRustComparators.valid helper85.blocks = true :=
  by decide +kernel
theorem helper86.comparisons : HayateRustComparators.valid helper86.blocks = true :=
  by decide +kernel
theorem plainDigest.comparisons : HayateRustComparators.valid plainDigest.blocks = true :=
  by decide +kernel
theorem helper88.comparisons : HayateRustComparators.valid helper88.blocks = true :=
  by decide +kernel
theorem helper89.comparisons : HayateRustComparators.valid helper89.blocks = true :=
  by decide +kernel
theorem helper90.comparisons : HayateRustComparators.valid helper90.blocks = true :=
  by decide +kernel
theorem helper91.comparisons : HayateRustComparators.valid helper91.blocks = true :=
  by decide +kernel
theorem helper92.comparisons : HayateRustComparators.valid helper92.blocks = true :=
  by decide +kernel
theorem extensionHash.comparisons : HayateRustComparators.valid extensionHash.blocks = true :=
  by decide +kernel
theorem helper94.comparisons : HayateRustComparators.valid helper94.blocks = true :=
  by decide +kernel
theorem liftDigest.comparisons : HayateRustComparators.valid liftDigest.blocks = true :=
  by decide +kernel
theorem internalNode.comparisons : HayateRustComparators.valid internalNode.blocks = true :=
  by decide +kernel
theorem helper97.comparisons : HayateRustComparators.valid helper97.blocks = true :=
  by decide +kernel
theorem helper98.comparisons : HayateRustComparators.valid helper98.blocks = true :=
  by decide +kernel
theorem helper99.comparisons : HayateRustComparators.valid helper99.blocks = true :=
  by decide +kernel
theorem helper100.comparisons : HayateRustComparators.valid helper100.blocks = true :=
  by decide +kernel
theorem helper101.comparisons : HayateRustComparators.valid helper101.blocks = true :=
  by decide +kernel
theorem helper102.comparisons : HayateRustComparators.valid helper102.blocks = true :=
  by decide +kernel
theorem helper103.comparisons : HayateRustComparators.valid helper103.blocks = true :=
  by decide +kernel
theorem helper104.comparisons : HayateRustComparators.valid helper104.blocks = true :=
  by decide +kernel
theorem helper105.comparisons : HayateRustComparators.valid helper105.blocks = true :=
  by decide +kernel
theorem helper106.comparisons : HayateRustComparators.valid helper106.blocks = true :=
  by decide +kernel
theorem extensionFixed.comparisons : HayateRustComparators.valid extensionFixed.blocks = true :=
  by decide +kernel
theorem tableCallback.comparisons : HayateRustComparators.valid tableCallback.blocks = true :=
  by decide +kernel
theorem helper109.comparisons : HayateRustComparators.valid helper109.blocks = true :=
  by decide +kernel
theorem helper110.comparisons : HayateRustComparators.valid helper110.blocks = true :=
  by decide +kernel
theorem helper111.comparisons : HayateRustComparators.valid helper111.blocks = true :=
  by decide +kernel
theorem helper112.comparisons : HayateRustComparators.valid helper112.blocks = true :=
  by decide +kernel
theorem helper113.comparisons : HayateRustComparators.valid helper113.blocks = true :=
  by decide +kernel
theorem helper114.comparisons : HayateRustComparators.valid helper114.blocks = true :=
  by decide +kernel
theorem tableWorker.comparisons : HayateRustComparators.valid tableWorker.blocks = true :=
  by decide +kernel
theorem helper116.comparisons : HayateRustComparators.valid helper116.blocks = true :=
  by decide +kernel
theorem helper117.comparisons : HayateRustComparators.valid helper117.blocks = true :=
  by decide +kernel
theorem tableLeaves.comparisons : HayateRustComparators.valid tableLeaves.blocks = true :=
  by decide +kernel
theorem tableBlock.comparisons : HayateRustComparators.valid tableBlock.blocks = true :=
  by decide +kernel
theorem callReadyDirect.comparisons : HayateRustComparators.valid callReadyDirect.blocks = true :=
  by decide +kernel
theorem callReadyBatch.comparisons : HayateRustComparators.valid callReadyBatch.blocks = true :=
  by decide +kernel
theorem callReadyPrefix.comparisons : HayateRustComparators.valid callReadyPrefix.blocks = true :=
  by decide +kernel
theorem callReadyWired.comparisons : HayateRustComparators.valid callReadyWired.blocks = true :=
  by decide +kernel
theorem serveDirect.comparisons : HayateRustComparators.valid serveDirect.blocks = true :=
  by decide +kernel
theorem serveBatch.comparisons : HayateRustComparators.valid serveBatch.blocks = true :=
  by decide +kernel
theorem servePrefix.comparisons : HayateRustComparators.valid servePrefix.blocks = true :=
  by decide +kernel
theorem serveWired.comparisons : HayateRustComparators.valid serveWired.blocks = true :=
  by decide +kernel

theorem comparisons_valid (i : Nat) : HayateRustComparators.valid (methods i) = true := by
  match i with
  | 0 => exact v16.comparisons
  | 1 => exact batch16.comparisons
  | 2 => exact wired.comparisons
  | 3 => exact v17.comparisons
  | 4 => exact general.comparisons
  | 5 => exact direct.comparisons
  | 6 => exact fused.comparisons
  | 7 => exact prefixed.comparisons
  | 8 => exact hadamard.comparisons
  | 9 => exact relation.comparisons
  | 10 => exact accumulator.comparisons
  | 11 => exact monomial.comparisons
  | 12 => exact prefixMono.comparisons
  | 13 => exact pair.comparisons
  | 14 => exact batchPair.comparisons
  | 15 => exact single.comparisons
  | 16 => exact batchSingle.comparisons
  | 17 => exact handoff.comparisons
  | 18 => exact handoffs.comparisons
  | 19 => exact key.comparisons
  | 20 => exact keyBatch.comparisons
  | 21 => exact lookup.comparisons
  | 22 => exact stacked.comparisons
  | 23 => exact algebra.comparisons
  | 24 => exact stackedAlgebra.comparisons
  | 25 => exact zero.comparisons
  | 26 => exact packedRounds.comparisons
  | 27 => exact packedVisits.comparisons
  | 28 => exact round.comparisons
  | 29 => exact zeroRounds.comparisons
  | 30 => exact checks.comparisons
  | 31 => exact batchFold.comparisons
  | 32 => exact batchFoldPlain.comparisons
  | 33 => exact lift.comparisons
  | 34 => exact plain.comparisons
  | 35 => exact liftChecks.comparisons
  | 36 => exact plainChecks.comparisons
  | 37 => exact liftOutsideFold.comparisons
  | 38 => exact plainOutsideFold.comparisons
  | 39 => exact liftChecksOutsideFold.comparisons
  | 40 => exact plainChecksOutsideFold.comparisons
  | 41 => exact plainEntry.comparisons
  | 42 => exact liftEntry.comparisons
  | 43 => exact dispatch.comparisons
  | 44 => exact plainEntryTrait.comparisons
  | 45 => exact liftEntryTrait.comparisons
  | 46 => exact callDirect.comparisons
  | 47 => exact callBatch.comparisons
  | 48 => exact callPrefix.comparisons
  | 49 => exact callWired.comparisons
  | 50 => exact plainStep.comparisons
  | 51 => exact liftStep.comparisons
  | 52 => exact beep.comparisons
  | 53 => exact liftStepOutsideFold.comparisons
  | 54 => exact plainStepOutsideFold.comparisons
  | 55 => exact profileHash.comparisons
  | 56 => exact trustedParent.comparisons
  | 57 => exact helper2.comparisons
  | 58 => exact helper3.comparisons
  | 59 => exact parentContexts.comparisons
  | 60 => exact mainOracles.comparisons
  | 61 => exact taus.comparisons
  | 62 => exact rotationLoop.comparisons
  | 63 => exact matrixContext.comparisons
  | 64 => exact helper9.comparisons
  | 65 => exact paramContexts.comparisons
  | 66 => exact virtualBind.comparisons
  | 67 => exact accBind.comparisons
  | 68 => exact helper13.comparisons
  | 69 => exact rotationStep.comparisons
  | 70 => exact matrixPoint.comparisons
  | 71 => exact matrixDigest.comparisons
  | 72 => exact helper17.comparisons
  | 73 => exact helper18.comparisons
  | 74 => exact helper19.comparisons
  | 75 => exact helper20.comparisons
  | 76 => exact helper21.comparisons
  | 77 => exact helper22.comparisons
  | 78 => exact inputBind.comparisons
  | 79 => exact knownPoint.comparisons
  | 80 => exact switchOracles.comparisons
  | 81 => exact stackDigest.comparisons
  | 82 => exact slotDigests.comparisons
  | 83 => exact helper28.comparisons
  | 84 => exact knownLoop.comparisons
  | 85 => exact extractLoop.comparisons
  | 86 => exact directPreflight.comparisons
  | 87 => exact multChild.comparisons
  | 88 => exact topProducts.comparisons
  | 89 => exact startProducts.comparisons
  | 90 => exact productLayers.comparisons
  | 91 => exact lookupFinish.comparisons
  | 92 => exact directUsed.comparisons
  | 93 => exact helper38.comparisons
  | 94 => exact helper39.comparisons
  | 95 => exact helper40.comparisons
  | 96 => exact beginDeferred.comparisons
  | 97 => exact plainGamma.comparisons
  | 98 => exact liftGamma.comparisons
  | 99 => exact helper44.comparisons
  | 100 => exact helper45.comparisons
  | 101 => exact stackedPreflight.comparisons
  | 102 => exact stackedUsed.comparisons
  | 103 => exact knownStep.comparisons
  | 104 => exact extractStep.comparisons
  | 105 => exact directIssue.comparisons
  | 106 => exact lookupChild.comparisons
  | 107 => exact repeatProducts.comparisons
  | 108 => exact productLayer.comparisons
  | 109 => exact helper54.comparisons
  | 110 => exact helper55.comparisons
  | 111 => exact variablePoint.comparisons
  | 112 => exact stageWeights.comparisons
  | 113 => exact helper58.comparisons
  | 114 => exact helper59.comparisons
  | 115 => exact stackedIssue.comparisons
  | 116 => exact directBind.comparisons
  | 117 => exact tupleDraw.comparisons
  | 118 => exact productCubics.comparisons
  | 119 => exact plainCube.comparisons
  | 120 => exact variableStep.comparisons
  | 121 => exact liftCube.comparisons
  | 122 => exact hiddenCube.comparisons
  | 123 => exact plainContext.comparisons
  | 124 => exact helper69.comparisons
  | 125 => exact helper70.comparisons
  | 126 => exact commitRoots.comparisons
  | 127 => exact quadraticSteps.comparisons
  | 128 => exact helper73.comparisons
  | 129 => exact proofOfWork.comparisons
  | 130 => exact indices.comparisons
  | 131 => exact extensionPath.comparisons
  | 132 => exact tablePaths.comparisons
  | 133 => exact liftContext.comparisons
  | 134 => exact extensionCoin.comparisons
  | 135 => exact drawRows.comparisons
  | 136 => exact helper81.comparisons
  | 137 => exact multiPath.comparisons
  | 138 => exact helper83.comparisons
  | 139 => exact stackedBind.comparisons
  | 140 => exact helper85.comparisons
  | 141 => exact helper86.comparisons
  | 142 => exact plainDigest.comparisons
  | 143 => exact helper88.comparisons
  | 144 => exact helper89.comparisons
  | 145 => exact helper90.comparisons
  | 146 => exact helper91.comparisons
  | 147 => exact helper92.comparisons
  | 148 => exact extensionHash.comparisons
  | 149 => exact helper94.comparisons
  | 150 => exact liftDigest.comparisons
  | 151 => exact internalNode.comparisons
  | 152 => exact helper97.comparisons
  | 153 => exact helper98.comparisons
  | 154 => exact helper99.comparisons
  | 155 => exact helper100.comparisons
  | 156 => exact helper101.comparisons
  | 157 => exact helper102.comparisons
  | 158 => exact helper103.comparisons
  | 159 => exact helper104.comparisons
  | 160 => exact helper105.comparisons
  | 161 => exact helper106.comparisons
  | 162 => exact extensionFixed.comparisons
  | 163 => exact tableCallback.comparisons
  | 164 => exact helper109.comparisons
  | 165 => exact helper110.comparisons
  | 166 => exact helper111.comparisons
  | 167 => exact helper112.comparisons
  | 168 => exact helper113.comparisons
  | 169 => exact helper114.comparisons
  | 170 => exact tableWorker.comparisons
  | 171 => exact helper116.comparisons
  | 172 => exact helper117.comparisons
  | 173 => exact tableLeaves.comparisons
  | 174 => exact tableBlock.comparisons
  | 175 => exact callReadyDirect.comparisons
  | 176 => exact callReadyBatch.comparisons
  | 177 => exact callReadyPrefix.comparisons
  | 178 => exact callReadyWired.comparisons
  | 179 => exact serveDirect.comparisons
  | 180 => exact serveBatch.comparisons
  | 181 => exact servePrefix.comparisons
  | 182 => exact serveWired.comparisons
  | _+183 => exact v16.comparisons

end FormalProof4FHE.HasteBoots.HayateRustSource
