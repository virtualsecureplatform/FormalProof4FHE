module
public import FormalProof4FHE.HasteBoots.HayateRustSource.Switches
public import FormalProof4FHE.HasteBoots.HayateRustBoolean

@[expose] public section
-- Generated from normal call sites by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource
set_option maxRecDepth 62000
set_option maxHeartbeats 32000000

theorem v16.polarity :
    HayateRustBoolean.validCalls v16.blocks v16.producers = true :=
  by decide +kernel
theorem batch16.polarity :
    HayateRustBoolean.validCalls batch16.blocks batch16.producers = true :=
  by decide +kernel
theorem wired.polarity :
    HayateRustBoolean.validCalls wired.blocks wired.producers = true :=
  by decide +kernel
theorem v17.polarity :
    HayateRustBoolean.validCalls v17.blocks v17.producers = true :=
  by decide +kernel
theorem general.polarity :
    HayateRustBoolean.validCalls general.blocks general.producers = true :=
  by decide +kernel
theorem direct.polarity :
    HayateRustBoolean.validCalls direct.blocks direct.producers = true :=
  by decide +kernel
theorem fused.polarity :
    HayateRustBoolean.validCalls fused.blocks fused.producers = true :=
  by decide +kernel
theorem prefixed.polarity :
    HayateRustBoolean.validCalls prefixed.blocks prefixed.producers = true :=
  by decide +kernel
theorem hadamard.polarity :
    HayateRustBoolean.validCalls hadamard.blocks hadamard.producers = true :=
  by decide +kernel
theorem relation.polarity :
    HayateRustBoolean.validCalls relation.blocks relation.producers = true :=
  by decide +kernel
theorem accumulator.polarity :
    HayateRustBoolean.validCalls accumulator.blocks accumulator.producers = true :=
  by decide +kernel
theorem monomial.polarity :
    HayateRustBoolean.validCalls monomial.blocks monomial.producers = true :=
  by decide +kernel
theorem prefixMono.polarity :
    HayateRustBoolean.validCalls prefixMono.blocks prefixMono.producers = true :=
  by decide +kernel
theorem pair.polarity :
    HayateRustBoolean.validCalls pair.blocks pair.producers = true :=
  by decide +kernel
theorem batchPair.polarity :
    HayateRustBoolean.validCalls batchPair.blocks batchPair.producers = true :=
  by decide +kernel
theorem single.polarity :
    HayateRustBoolean.validCalls single.blocks single.producers = true :=
  by decide +kernel
theorem batchSingle.polarity :
    HayateRustBoolean.validCalls batchSingle.blocks batchSingle.producers = true :=
  by decide +kernel
theorem handoff.polarity :
    HayateRustBoolean.validCalls handoff.blocks handoff.producers = true :=
  by decide +kernel
theorem handoffs.polarity :
    HayateRustBoolean.validCalls handoffs.blocks handoffs.producers = true :=
  by decide +kernel
theorem key.polarity :
    HayateRustBoolean.validCalls key.blocks key.producers = true :=
  by decide +kernel
theorem keyBatch.polarity :
    HayateRustBoolean.validCalls keyBatch.blocks keyBatch.producers = true :=
  by decide +kernel
theorem lookup.polarity :
    HayateRustBoolean.validCalls lookup.blocks lookup.producers = true :=
  by decide +kernel
theorem stacked.polarity :
    HayateRustBoolean.validCalls stacked.blocks stacked.producers = true :=
  by decide +kernel
theorem algebra.polarity :
    HayateRustBoolean.validCalls algebra.blocks algebra.producers = true :=
  by decide +kernel
theorem stackedAlgebra.polarity :
    HayateRustBoolean.validCalls stackedAlgebra.blocks stackedAlgebra.producers = true :=
  by decide +kernel
theorem zero.polarity :
    HayateRustBoolean.validCalls zero.blocks zero.producers = true :=
  by decide +kernel
theorem packedRounds.polarity :
    HayateRustBoolean.validCalls packedRounds.blocks packedRounds.producers = true :=
  by decide +kernel
theorem packedVisits.polarity :
    HayateRustBoolean.validCalls packedVisits.blocks packedVisits.producers = true :=
  by decide +kernel
theorem round.polarity :
    HayateRustBoolean.validCalls round.blocks round.producers = true :=
  by decide +kernel
theorem zeroRounds.polarity :
    HayateRustBoolean.validCalls zeroRounds.blocks zeroRounds.producers = true :=
  by decide +kernel
theorem checks.polarity :
    HayateRustBoolean.validCalls checks.blocks checks.producers = true :=
  by decide +kernel
theorem batchFold.polarity :
    HayateRustBoolean.validCalls batchFold.blocks batchFold.producers = true :=
  by decide +kernel
theorem batchFoldPlain.polarity :
    HayateRustBoolean.validCalls batchFoldPlain.blocks batchFoldPlain.producers = true :=
  by decide +kernel
theorem lift.polarity :
    HayateRustBoolean.validCalls lift.blocks lift.producers = true :=
  by decide +kernel
theorem plain.polarity :
    HayateRustBoolean.validCalls plain.blocks plain.producers = true :=
  by decide +kernel
theorem liftChecks.polarity :
    HayateRustBoolean.validCalls liftChecks.blocks liftChecks.producers = true :=
  by decide +kernel
theorem plainChecks.polarity :
    HayateRustBoolean.validCalls plainChecks.blocks plainChecks.producers = true :=
  by decide +kernel
theorem liftOutsideFold.polarity :
    HayateRustBoolean.validCalls liftOutsideFold.blocks liftOutsideFold.producers = true :=
  by decide +kernel
theorem plainOutsideFold.polarity :
    HayateRustBoolean.validCalls plainOutsideFold.blocks plainOutsideFold.producers = true :=
  by decide +kernel
theorem liftChecksOutsideFold.polarity :
    HayateRustBoolean.validCalls liftChecksOutsideFold.blocks liftChecksOutsideFold.producers = true :=
  by decide +kernel
theorem plainChecksOutsideFold.polarity :
    HayateRustBoolean.validCalls plainChecksOutsideFold.blocks plainChecksOutsideFold.producers = true :=
  by decide +kernel
theorem plainEntry.polarity :
    HayateRustBoolean.validCalls plainEntry.blocks plainEntry.producers = true :=
  by decide +kernel
theorem liftEntry.polarity :
    HayateRustBoolean.validCalls liftEntry.blocks liftEntry.producers = true :=
  by decide +kernel
theorem dispatch.polarity :
    HayateRustBoolean.validCalls dispatch.blocks dispatch.producers = true :=
  by decide +kernel
theorem plainEntryTrait.polarity :
    HayateRustBoolean.validCalls plainEntryTrait.blocks plainEntryTrait.producers = true :=
  by decide +kernel
theorem liftEntryTrait.polarity :
    HayateRustBoolean.validCalls liftEntryTrait.blocks liftEntryTrait.producers = true :=
  by decide +kernel
theorem callDirect.polarity :
    HayateRustBoolean.validCalls callDirect.blocks callDirect.producers = true :=
  by decide +kernel
theorem callBatch.polarity :
    HayateRustBoolean.validCalls callBatch.blocks callBatch.producers = true :=
  by decide +kernel
theorem callPrefix.polarity :
    HayateRustBoolean.validCalls callPrefix.blocks callPrefix.producers = true :=
  by decide +kernel
theorem callWired.polarity :
    HayateRustBoolean.validCalls callWired.blocks callWired.producers = true :=
  by decide +kernel
theorem plainStep.polarity :
    HayateRustBoolean.validCalls plainStep.blocks plainStep.producers = true :=
  by decide +kernel
theorem liftStep.polarity :
    HayateRustBoolean.validCalls liftStep.blocks liftStep.producers = true :=
  by decide +kernel
theorem beep.polarity :
    HayateRustBoolean.validCalls beep.blocks beep.producers = true :=
  by decide +kernel
theorem liftStepOutsideFold.polarity :
    HayateRustBoolean.validCalls liftStepOutsideFold.blocks liftStepOutsideFold.producers = true :=
  by decide +kernel
theorem plainStepOutsideFold.polarity :
    HayateRustBoolean.validCalls plainStepOutsideFold.blocks plainStepOutsideFold.producers = true :=
  by decide +kernel
theorem profileHash.polarity :
    HayateRustBoolean.validCalls profileHash.blocks profileHash.producers = true :=
  by decide +kernel
theorem trustedParent.polarity :
    HayateRustBoolean.validCalls trustedParent.blocks trustedParent.producers = true :=
  by decide +kernel
theorem helper2.polarity :
    HayateRustBoolean.validCalls helper2.blocks helper2.producers = true :=
  by decide +kernel
theorem helper3.polarity :
    HayateRustBoolean.validCalls helper3.blocks helper3.producers = true :=
  by decide +kernel
theorem parentContexts.polarity :
    HayateRustBoolean.validCalls parentContexts.blocks parentContexts.producers = true :=
  by decide +kernel
theorem mainOracles.polarity :
    HayateRustBoolean.validCalls mainOracles.blocks mainOracles.producers = true :=
  by decide +kernel
theorem taus.polarity :
    HayateRustBoolean.validCalls taus.blocks taus.producers = true :=
  by decide +kernel
theorem rotationLoop.polarity :
    HayateRustBoolean.validCalls rotationLoop.blocks rotationLoop.producers = true :=
  by decide +kernel
theorem matrixContext.polarity :
    HayateRustBoolean.validCalls matrixContext.blocks matrixContext.producers = true :=
  by decide +kernel
theorem helper9.polarity :
    HayateRustBoolean.validCalls helper9.blocks helper9.producers = true :=
  by decide +kernel
theorem paramContexts.polarity :
    HayateRustBoolean.validCalls paramContexts.blocks paramContexts.producers = true :=
  by decide +kernel
theorem virtualBind.polarity :
    HayateRustBoolean.validCalls virtualBind.blocks virtualBind.producers = true :=
  by decide +kernel
theorem accBind.polarity :
    HayateRustBoolean.validCalls accBind.blocks accBind.producers = true :=
  by decide +kernel
theorem helper13.polarity :
    HayateRustBoolean.validCalls helper13.blocks helper13.producers = true :=
  by decide +kernel
theorem rotationStep.polarity :
    HayateRustBoolean.validCalls rotationStep.blocks rotationStep.producers = true :=
  by decide +kernel
theorem matrixPoint.polarity :
    HayateRustBoolean.validCalls matrixPoint.blocks matrixPoint.producers = true :=
  by decide +kernel
theorem matrixDigest.polarity :
    HayateRustBoolean.validCalls matrixDigest.blocks matrixDigest.producers = true :=
  by decide +kernel
theorem helper17.polarity :
    HayateRustBoolean.validCalls helper17.blocks helper17.producers = true :=
  by decide +kernel
theorem helper18.polarity :
    HayateRustBoolean.validCalls helper18.blocks helper18.producers = true :=
  by decide +kernel
theorem helper19.polarity :
    HayateRustBoolean.validCalls helper19.blocks helper19.producers = true :=
  by decide +kernel
theorem helper20.polarity :
    HayateRustBoolean.validCalls helper20.blocks helper20.producers = true :=
  by decide +kernel
theorem helper21.polarity :
    HayateRustBoolean.validCalls helper21.blocks helper21.producers = true :=
  by decide +kernel
theorem helper22.polarity :
    HayateRustBoolean.validCalls helper22.blocks helper22.producers = true :=
  by decide +kernel
theorem inputBind.polarity :
    HayateRustBoolean.validCalls inputBind.blocks inputBind.producers = true :=
  by decide +kernel
theorem knownPoint.polarity :
    HayateRustBoolean.validCalls knownPoint.blocks knownPoint.producers = true :=
  by decide +kernel
theorem switchOracles.polarity :
    HayateRustBoolean.validCalls switchOracles.blocks switchOracles.producers = true :=
  by decide +kernel
theorem stackDigest.polarity :
    HayateRustBoolean.validCalls stackDigest.blocks stackDigest.producers = true :=
  by decide +kernel
theorem slotDigests.polarity :
    HayateRustBoolean.validCalls slotDigests.blocks slotDigests.producers = true :=
  by decide +kernel
theorem helper28.polarity :
    HayateRustBoolean.validCalls helper28.blocks helper28.producers = true :=
  by decide +kernel
theorem knownLoop.polarity :
    HayateRustBoolean.validCalls knownLoop.blocks knownLoop.producers = true :=
  by decide +kernel
theorem extractLoop.polarity :
    HayateRustBoolean.validCalls extractLoop.blocks extractLoop.producers = true :=
  by decide +kernel
theorem directPreflight.polarity :
    HayateRustBoolean.validCalls directPreflight.blocks directPreflight.producers = true :=
  by decide +kernel
theorem multChild.polarity :
    HayateRustBoolean.validCalls multChild.blocks multChild.producers = true :=
  by decide +kernel
theorem topProducts.polarity :
    HayateRustBoolean.validCalls topProducts.blocks topProducts.producers = true :=
  by decide +kernel
theorem startProducts.polarity :
    HayateRustBoolean.validCalls startProducts.blocks startProducts.producers = true :=
  by decide +kernel
theorem productLayers.polarity :
    HayateRustBoolean.validCalls productLayers.blocks productLayers.producers = true :=
  by decide +kernel
theorem lookupFinish.polarity :
    HayateRustBoolean.validCalls lookupFinish.blocks lookupFinish.producers = true :=
  by decide +kernel
theorem directUsed.polarity :
    HayateRustBoolean.validCalls directUsed.blocks directUsed.producers = true :=
  by decide +kernel
theorem helper38.polarity :
    HayateRustBoolean.validCalls helper38.blocks helper38.producers = true :=
  by decide +kernel
theorem helper39.polarity :
    HayateRustBoolean.validCalls helper39.blocks helper39.producers = true :=
  by decide +kernel
theorem helper40.polarity :
    HayateRustBoolean.validCalls helper40.blocks helper40.producers = true :=
  by decide +kernel
theorem beginDeferred.polarity :
    HayateRustBoolean.validCalls beginDeferred.blocks beginDeferred.producers = true :=
  by decide +kernel
theorem plainGamma.polarity :
    HayateRustBoolean.validCalls plainGamma.blocks plainGamma.producers = true :=
  by decide +kernel
theorem liftGamma.polarity :
    HayateRustBoolean.validCalls liftGamma.blocks liftGamma.producers = true :=
  by decide +kernel
theorem helper44.polarity :
    HayateRustBoolean.validCalls helper44.blocks helper44.producers = true :=
  by decide +kernel
theorem helper45.polarity :
    HayateRustBoolean.validCalls helper45.blocks helper45.producers = true :=
  by decide +kernel
theorem stackedPreflight.polarity :
    HayateRustBoolean.validCalls stackedPreflight.blocks stackedPreflight.producers = true :=
  by decide +kernel
theorem stackedUsed.polarity :
    HayateRustBoolean.validCalls stackedUsed.blocks stackedUsed.producers = true :=
  by decide +kernel
theorem knownStep.polarity :
    HayateRustBoolean.validCalls knownStep.blocks knownStep.producers = true :=
  by decide +kernel
theorem extractStep.polarity :
    HayateRustBoolean.validCalls extractStep.blocks extractStep.producers = true :=
  by decide +kernel
theorem directIssue.polarity :
    HayateRustBoolean.validCalls directIssue.blocks directIssue.producers = true :=
  by decide +kernel
theorem lookupChild.polarity :
    HayateRustBoolean.validCalls lookupChild.blocks lookupChild.producers = true :=
  by decide +kernel
theorem repeatProducts.polarity :
    HayateRustBoolean.validCalls repeatProducts.blocks repeatProducts.producers = true :=
  by decide +kernel
theorem productLayer.polarity :
    HayateRustBoolean.validCalls productLayer.blocks productLayer.producers = true :=
  by decide +kernel
theorem helper54.polarity :
    HayateRustBoolean.validCalls helper54.blocks helper54.producers = true :=
  by decide +kernel
theorem helper55.polarity :
    HayateRustBoolean.validCalls helper55.blocks helper55.producers = true :=
  by decide +kernel
theorem variablePoint.polarity :
    HayateRustBoolean.validCalls variablePoint.blocks variablePoint.producers = true :=
  by decide +kernel
theorem stageWeights.polarity :
    HayateRustBoolean.validCalls stageWeights.blocks stageWeights.producers = true :=
  by decide +kernel
theorem helper58.polarity :
    HayateRustBoolean.validCalls helper58.blocks helper58.producers = true :=
  by decide +kernel
theorem helper59.polarity :
    HayateRustBoolean.validCalls helper59.blocks helper59.producers = true :=
  by decide +kernel
theorem stackedIssue.polarity :
    HayateRustBoolean.validCalls stackedIssue.blocks stackedIssue.producers = true :=
  by decide +kernel
theorem directBind.polarity :
    HayateRustBoolean.validCalls directBind.blocks directBind.producers = true :=
  by decide +kernel
theorem tupleDraw.polarity :
    HayateRustBoolean.validCalls tupleDraw.blocks tupleDraw.producers = true :=
  by decide +kernel
theorem productCubics.polarity :
    HayateRustBoolean.validCalls productCubics.blocks productCubics.producers = true :=
  by decide +kernel
theorem plainCube.polarity :
    HayateRustBoolean.validCalls plainCube.blocks plainCube.producers = true :=
  by decide +kernel
theorem variableStep.polarity :
    HayateRustBoolean.validCalls variableStep.blocks variableStep.producers = true :=
  by decide +kernel
theorem liftCube.polarity :
    HayateRustBoolean.validCalls liftCube.blocks liftCube.producers = true :=
  by decide +kernel
theorem hiddenCube.polarity :
    HayateRustBoolean.validCalls hiddenCube.blocks hiddenCube.producers = true :=
  by decide +kernel
theorem plainContext.polarity :
    HayateRustBoolean.validCalls plainContext.blocks plainContext.producers = true :=
  by decide +kernel
theorem helper69.polarity :
    HayateRustBoolean.validCalls helper69.blocks helper69.producers = true :=
  by decide +kernel
theorem helper70.polarity :
    HayateRustBoolean.validCalls helper70.blocks helper70.producers = true :=
  by decide +kernel
theorem commitRoots.polarity :
    HayateRustBoolean.validCalls commitRoots.blocks commitRoots.producers = true :=
  by decide +kernel
theorem quadraticSteps.polarity :
    HayateRustBoolean.validCalls quadraticSteps.blocks quadraticSteps.producers = true :=
  by decide +kernel
theorem helper73.polarity :
    HayateRustBoolean.validCalls helper73.blocks helper73.producers = true :=
  by decide +kernel
theorem proofOfWork.polarity :
    HayateRustBoolean.validCalls proofOfWork.blocks proofOfWork.producers = true :=
  by decide +kernel
theorem indices.polarity :
    HayateRustBoolean.validCalls indices.blocks indices.producers = true :=
  by decide +kernel
theorem extensionPath.polarity :
    HayateRustBoolean.validCalls extensionPath.blocks extensionPath.producers = true :=
  by decide +kernel
theorem tablePaths.polarity :
    HayateRustBoolean.validCalls tablePaths.blocks tablePaths.producers = true :=
  by decide +kernel
theorem liftContext.polarity :
    HayateRustBoolean.validCalls liftContext.blocks liftContext.producers = true :=
  by decide +kernel
theorem extensionCoin.polarity :
    HayateRustBoolean.validCalls extensionCoin.blocks extensionCoin.producers = true :=
  by decide +kernel
theorem drawRows.polarity :
    HayateRustBoolean.validCalls drawRows.blocks drawRows.producers = true :=
  by decide +kernel
theorem helper81.polarity :
    HayateRustBoolean.validCalls helper81.blocks helper81.producers = true :=
  by decide +kernel
theorem multiPath.polarity :
    HayateRustBoolean.validCalls multiPath.blocks multiPath.producers = true :=
  by decide +kernel
theorem helper83.polarity :
    HayateRustBoolean.validCalls helper83.blocks helper83.producers = true :=
  by decide +kernel
theorem stackedBind.polarity :
    HayateRustBoolean.validCalls stackedBind.blocks stackedBind.producers = true :=
  by decide +kernel
theorem helper85.polarity :
    HayateRustBoolean.validCalls helper85.blocks helper85.producers = true :=
  by decide +kernel
theorem helper86.polarity :
    HayateRustBoolean.validCalls helper86.blocks helper86.producers = true :=
  by decide +kernel
theorem plainDigest.polarity :
    HayateRustBoolean.validCalls plainDigest.blocks plainDigest.producers = true :=
  by decide +kernel
theorem helper88.polarity :
    HayateRustBoolean.validCalls helper88.blocks helper88.producers = true :=
  by decide +kernel
theorem helper89.polarity :
    HayateRustBoolean.validCalls helper89.blocks helper89.producers = true :=
  by decide +kernel
theorem helper90.polarity :
    HayateRustBoolean.validCalls helper90.blocks helper90.producers = true :=
  by decide +kernel
theorem helper91.polarity :
    HayateRustBoolean.validCalls helper91.blocks helper91.producers = true :=
  by decide +kernel
theorem helper92.polarity :
    HayateRustBoolean.validCalls helper92.blocks helper92.producers = true :=
  by decide +kernel
theorem extensionHash.polarity :
    HayateRustBoolean.validCalls extensionHash.blocks extensionHash.producers = true :=
  by decide +kernel
theorem helper94.polarity :
    HayateRustBoolean.validCalls helper94.blocks helper94.producers = true :=
  by decide +kernel
theorem liftDigest.polarity :
    HayateRustBoolean.validCalls liftDigest.blocks liftDigest.producers = true :=
  by decide +kernel
theorem internalNode.polarity :
    HayateRustBoolean.validCalls internalNode.blocks internalNode.producers = true :=
  by decide +kernel
theorem helper97.polarity :
    HayateRustBoolean.validCalls helper97.blocks helper97.producers = true :=
  by decide +kernel
theorem helper98.polarity :
    HayateRustBoolean.validCalls helper98.blocks helper98.producers = true :=
  by decide +kernel
theorem helper99.polarity :
    HayateRustBoolean.validCalls helper99.blocks helper99.producers = true :=
  by decide +kernel
theorem helper100.polarity :
    HayateRustBoolean.validCalls helper100.blocks helper100.producers = true :=
  by decide +kernel
theorem helper101.polarity :
    HayateRustBoolean.validCalls helper101.blocks helper101.producers = true :=
  by decide +kernel
theorem helper102.polarity :
    HayateRustBoolean.validCalls helper102.blocks helper102.producers = true :=
  by decide +kernel
theorem helper103.polarity :
    HayateRustBoolean.validCalls helper103.blocks helper103.producers = true :=
  by decide +kernel
theorem helper104.polarity :
    HayateRustBoolean.validCalls helper104.blocks helper104.producers = true :=
  by decide +kernel
theorem helper105.polarity :
    HayateRustBoolean.validCalls helper105.blocks helper105.producers = true :=
  by decide +kernel
theorem helper106.polarity :
    HayateRustBoolean.validCalls helper106.blocks helper106.producers = true :=
  by decide +kernel
theorem extensionFixed.polarity :
    HayateRustBoolean.validCalls extensionFixed.blocks extensionFixed.producers = true :=
  by decide +kernel
theorem tableCallback.polarity :
    HayateRustBoolean.validCalls tableCallback.blocks tableCallback.producers = true :=
  by decide +kernel
theorem helper109.polarity :
    HayateRustBoolean.validCalls helper109.blocks helper109.producers = true :=
  by decide +kernel
theorem helper110.polarity :
    HayateRustBoolean.validCalls helper110.blocks helper110.producers = true :=
  by decide +kernel
theorem helper111.polarity :
    HayateRustBoolean.validCalls helper111.blocks helper111.producers = true :=
  by decide +kernel
theorem helper112.polarity :
    HayateRustBoolean.validCalls helper112.blocks helper112.producers = true :=
  by decide +kernel
theorem helper113.polarity :
    HayateRustBoolean.validCalls helper113.blocks helper113.producers = true :=
  by decide +kernel
theorem helper114.polarity :
    HayateRustBoolean.validCalls helper114.blocks helper114.producers = true :=
  by decide +kernel
theorem tableWorker.polarity :
    HayateRustBoolean.validCalls tableWorker.blocks tableWorker.producers = true :=
  by decide +kernel
theorem helper116.polarity :
    HayateRustBoolean.validCalls helper116.blocks helper116.producers = true :=
  by decide +kernel
theorem helper117.polarity :
    HayateRustBoolean.validCalls helper117.blocks helper117.producers = true :=
  by decide +kernel
theorem tableLeaves.polarity :
    HayateRustBoolean.validCalls tableLeaves.blocks tableLeaves.producers = true :=
  by decide +kernel
theorem tableBlock.polarity :
    HayateRustBoolean.validCalls tableBlock.blocks tableBlock.producers = true :=
  by decide +kernel
theorem callReadyDirect.polarity :
    HayateRustBoolean.validCalls callReadyDirect.blocks callReadyDirect.producers = true :=
  by decide +kernel
theorem callReadyBatch.polarity :
    HayateRustBoolean.validCalls callReadyBatch.blocks callReadyBatch.producers = true :=
  by decide +kernel
theorem callReadyPrefix.polarity :
    HayateRustBoolean.validCalls callReadyPrefix.blocks callReadyPrefix.producers = true :=
  by decide +kernel
theorem callReadyWired.polarity :
    HayateRustBoolean.validCalls callReadyWired.blocks callReadyWired.producers = true :=
  by decide +kernel
theorem serveDirect.polarity :
    HayateRustBoolean.validCalls serveDirect.blocks serveDirect.producers = true :=
  by decide +kernel
theorem serveBatch.polarity :
    HayateRustBoolean.validCalls serveBatch.blocks serveBatch.producers = true :=
  by decide +kernel
theorem servePrefix.polarity :
    HayateRustBoolean.validCalls servePrefix.blocks servePrefix.producers = true :=
  by decide +kernel
theorem serveWired.polarity :
    HayateRustBoolean.validCalls serveWired.blocks serveWired.producers = true :=
  by decide +kernel

theorem polarity_valid (i : Nat) :
    HayateRustBoolean.validCalls (methods i) (producers i) = true := by
  match i with
  | 0 => exact v16.polarity
  | 1 => exact batch16.polarity
  | 2 => exact wired.polarity
  | 3 => exact v17.polarity
  | 4 => exact general.polarity
  | 5 => exact direct.polarity
  | 6 => exact fused.polarity
  | 7 => exact prefixed.polarity
  | 8 => exact hadamard.polarity
  | 9 => exact relation.polarity
  | 10 => exact accumulator.polarity
  | 11 => exact monomial.polarity
  | 12 => exact prefixMono.polarity
  | 13 => exact pair.polarity
  | 14 => exact batchPair.polarity
  | 15 => exact single.polarity
  | 16 => exact batchSingle.polarity
  | 17 => exact handoff.polarity
  | 18 => exact handoffs.polarity
  | 19 => exact key.polarity
  | 20 => exact keyBatch.polarity
  | 21 => exact lookup.polarity
  | 22 => exact stacked.polarity
  | 23 => exact algebra.polarity
  | 24 => exact stackedAlgebra.polarity
  | 25 => exact zero.polarity
  | 26 => exact packedRounds.polarity
  | 27 => exact packedVisits.polarity
  | 28 => exact round.polarity
  | 29 => exact zeroRounds.polarity
  | 30 => exact checks.polarity
  | 31 => exact batchFold.polarity
  | 32 => exact batchFoldPlain.polarity
  | 33 => exact lift.polarity
  | 34 => exact plain.polarity
  | 35 => exact liftChecks.polarity
  | 36 => exact plainChecks.polarity
  | 37 => exact liftOutsideFold.polarity
  | 38 => exact plainOutsideFold.polarity
  | 39 => exact liftChecksOutsideFold.polarity
  | 40 => exact plainChecksOutsideFold.polarity
  | 41 => exact plainEntry.polarity
  | 42 => exact liftEntry.polarity
  | 43 => exact dispatch.polarity
  | 44 => exact plainEntryTrait.polarity
  | 45 => exact liftEntryTrait.polarity
  | 46 => exact callDirect.polarity
  | 47 => exact callBatch.polarity
  | 48 => exact callPrefix.polarity
  | 49 => exact callWired.polarity
  | 50 => exact plainStep.polarity
  | 51 => exact liftStep.polarity
  | 52 => exact beep.polarity
  | 53 => exact liftStepOutsideFold.polarity
  | 54 => exact plainStepOutsideFold.polarity
  | 55 => exact profileHash.polarity
  | 56 => exact trustedParent.polarity
  | 57 => exact helper2.polarity
  | 58 => exact helper3.polarity
  | 59 => exact parentContexts.polarity
  | 60 => exact mainOracles.polarity
  | 61 => exact taus.polarity
  | 62 => exact rotationLoop.polarity
  | 63 => exact matrixContext.polarity
  | 64 => exact helper9.polarity
  | 65 => exact paramContexts.polarity
  | 66 => exact virtualBind.polarity
  | 67 => exact accBind.polarity
  | 68 => exact helper13.polarity
  | 69 => exact rotationStep.polarity
  | 70 => exact matrixPoint.polarity
  | 71 => exact matrixDigest.polarity
  | 72 => exact helper17.polarity
  | 73 => exact helper18.polarity
  | 74 => exact helper19.polarity
  | 75 => exact helper20.polarity
  | 76 => exact helper21.polarity
  | 77 => exact helper22.polarity
  | 78 => exact inputBind.polarity
  | 79 => exact knownPoint.polarity
  | 80 => exact switchOracles.polarity
  | 81 => exact stackDigest.polarity
  | 82 => exact slotDigests.polarity
  | 83 => exact helper28.polarity
  | 84 => exact knownLoop.polarity
  | 85 => exact extractLoop.polarity
  | 86 => exact directPreflight.polarity
  | 87 => exact multChild.polarity
  | 88 => exact topProducts.polarity
  | 89 => exact startProducts.polarity
  | 90 => exact productLayers.polarity
  | 91 => exact lookupFinish.polarity
  | 92 => exact directUsed.polarity
  | 93 => exact helper38.polarity
  | 94 => exact helper39.polarity
  | 95 => exact helper40.polarity
  | 96 => exact beginDeferred.polarity
  | 97 => exact plainGamma.polarity
  | 98 => exact liftGamma.polarity
  | 99 => exact helper44.polarity
  | 100 => exact helper45.polarity
  | 101 => exact stackedPreflight.polarity
  | 102 => exact stackedUsed.polarity
  | 103 => exact knownStep.polarity
  | 104 => exact extractStep.polarity
  | 105 => exact directIssue.polarity
  | 106 => exact lookupChild.polarity
  | 107 => exact repeatProducts.polarity
  | 108 => exact productLayer.polarity
  | 109 => exact helper54.polarity
  | 110 => exact helper55.polarity
  | 111 => exact variablePoint.polarity
  | 112 => exact stageWeights.polarity
  | 113 => exact helper58.polarity
  | 114 => exact helper59.polarity
  | 115 => exact stackedIssue.polarity
  | 116 => exact directBind.polarity
  | 117 => exact tupleDraw.polarity
  | 118 => exact productCubics.polarity
  | 119 => exact plainCube.polarity
  | 120 => exact variableStep.polarity
  | 121 => exact liftCube.polarity
  | 122 => exact hiddenCube.polarity
  | 123 => exact plainContext.polarity
  | 124 => exact helper69.polarity
  | 125 => exact helper70.polarity
  | 126 => exact commitRoots.polarity
  | 127 => exact quadraticSteps.polarity
  | 128 => exact helper73.polarity
  | 129 => exact proofOfWork.polarity
  | 130 => exact indices.polarity
  | 131 => exact extensionPath.polarity
  | 132 => exact tablePaths.polarity
  | 133 => exact liftContext.polarity
  | 134 => exact extensionCoin.polarity
  | 135 => exact drawRows.polarity
  | 136 => exact helper81.polarity
  | 137 => exact multiPath.polarity
  | 138 => exact helper83.polarity
  | 139 => exact stackedBind.polarity
  | 140 => exact helper85.polarity
  | 141 => exact helper86.polarity
  | 142 => exact plainDigest.polarity
  | 143 => exact helper88.polarity
  | 144 => exact helper89.polarity
  | 145 => exact helper90.polarity
  | 146 => exact helper91.polarity
  | 147 => exact helper92.polarity
  | 148 => exact extensionHash.polarity
  | 149 => exact helper94.polarity
  | 150 => exact liftDigest.polarity
  | 151 => exact internalNode.polarity
  | 152 => exact helper97.polarity
  | 153 => exact helper98.polarity
  | 154 => exact helper99.polarity
  | 155 => exact helper100.polarity
  | 156 => exact helper101.polarity
  | 157 => exact helper102.polarity
  | 158 => exact helper103.polarity
  | 159 => exact helper104.polarity
  | 160 => exact helper105.polarity
  | 161 => exact helper106.polarity
  | 162 => exact extensionFixed.polarity
  | 163 => exact tableCallback.polarity
  | 164 => exact helper109.polarity
  | 165 => exact helper110.polarity
  | 166 => exact helper111.polarity
  | 167 => exact helper112.polarity
  | 168 => exact helper113.polarity
  | 169 => exact helper114.polarity
  | 170 => exact tableWorker.polarity
  | 171 => exact helper116.polarity
  | 172 => exact helper117.polarity
  | 173 => exact tableLeaves.polarity
  | 174 => exact tableBlock.polarity
  | 175 => exact callReadyDirect.polarity
  | 176 => exact callReadyBatch.polarity
  | 177 => exact callReadyPrefix.polarity
  | 178 => exact callReadyWired.polarity
  | 179 => exact serveDirect.polarity
  | 180 => exact serveBatch.polarity
  | 181 => exact servePrefix.polarity
  | 182 => exact serveWired.polarity
  | _+183 => exact v16.polarity

end FormalProof4FHE.HasteBoots.HayateRustSource
