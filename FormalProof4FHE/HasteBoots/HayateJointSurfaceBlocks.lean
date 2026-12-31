module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceTable
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceBlocksSnarks
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceBlocksLookup
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceBlocksZero
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceBlocksSurface
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceBlocksForwards
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceBlocksHelpers0
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceBlocksHelpers1
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceBlocksHelpers2
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceBlocksHelpers3
public import FormalProof4FHE.HasteBoots.HayateRustMir

@[expose] public section
-- Generated from the normal ULLBC blocks by scripts/check-hayate-joint-surface.py.
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

set_option maxRecDepth 52000
set_option maxHeartbeats 18000000

def methods : Nat → HayateRustMir.Method
  | 0 => v16.blocks
  | 1 => batch16.blocks
  | 2 => wired.blocks
  | 3 => v17.blocks
  | 4 => general.blocks
  | 5 => direct.blocks
  | 6 => fused.blocks
  | 7 => prefixed.blocks
  | 8 => hadamard.blocks
  | 9 => relation.blocks
  | 10 => accumulator.blocks
  | 11 => monomial.blocks
  | 12 => prefixMono.blocks
  | 13 => pair.blocks
  | 14 => batchPair.blocks
  | 15 => single.blocks
  | 16 => batchSingle.blocks
  | 17 => handoff.blocks
  | 18 => handoffs.blocks
  | 19 => key.blocks
  | 20 => keyBatch.blocks
  | 21 => lookup.blocks
  | 22 => stacked.blocks
  | 23 => algebra.blocks
  | 24 => stackedAlgebra.blocks
  | 25 => zero.blocks
  | 26 => packedRounds.blocks
  | 27 => packedVisits.blocks
  | 28 => round.blocks
  | 29 => zeroRounds.blocks
  | 30 => checks.blocks
  | 31 => callDirect.blocks
  | 32 => callBatch.blocks
  | 33 => callPrefix.blocks
  | 34 => callWired.blocks
  | 35 => plainEntry.blocks
  | 36 => liftEntry.blocks
  | 37 => profileHash.blocks
  | 38 => trustedParent.blocks
  | 39 => helper2.blocks
  | 40 => helper3.blocks
  | 41 => parentContexts.blocks
  | 42 => mainOracles.blocks
  | 43 => taus.blocks
  | 44 => rotationLoop.blocks
  | 45 => helper8.blocks
  | 46 => paramContexts.blocks
  | 47 => virtualBind.blocks
  | 48 => accBind.blocks
  | 49 => helper12.blocks
  | 50 => rotationStep.blocks
  | 51 => matrixPoint.blocks
  | 52 => helper15.blocks
  | 53 => helper16.blocks
  | 54 => helper17.blocks
  | 55 => helper18.blocks
  | 56 => helper19.blocks
  | 57 => helper20.blocks
  | 58 => inputBind.blocks
  | 59 => knownPoint.blocks
  | 60 => switchOracles.blocks
  | 61 => stackDigest.blocks
  | 62 => slotDigests.blocks
  | 63 => helper26.blocks
  | 64 => knownLoop.blocks
  | 65 => extractLoop.blocks
  | 66 => directPreflight.blocks
  | 67 => multChild.blocks
  | 68 => topProducts.blocks
  | 69 => startProducts.blocks
  | 70 => productLayers.blocks
  | 71 => lookupFinish.blocks
  | 72 => directUsed.blocks
  | 73 => helper36.blocks
  | 74 => helper37.blocks
  | 75 => helper38.blocks
  | 76 => stackedPreflight.blocks
  | 77 => stackedUsed.blocks
  | 78 => knownStep.blocks
  | 79 => extractStep.blocks
  | 80 => directIssue.blocks
  | 81 => lookupChild.blocks
  | 82 => repeatProducts.blocks
  | 83 => productLayer.blocks
  | 84 => helper47.blocks
  | 85 => helper48.blocks
  | 86 => stackedIssue.blocks
  | 87 => directBind.blocks
  | 88 => tupleDraw.blocks
  | 89 => productCubics.blocks
  | 90 => stackedBind.blocks
  | 91 => helper54.blocks
  | _ => v16.blocks

theorem compiled_methods (i : Nat) :
    HayateRustMir.Compiles (methods i) (library i) := by
  match i with
  | 0 => exact v16.compiled
  | 1 => exact batch16.compiled
  | 2 => exact wired.compiled
  | 3 => exact v17.compiled
  | 4 => exact general.compiled
  | 5 => exact direct.compiled
  | 6 => exact fused.compiled
  | 7 => exact prefixed.compiled
  | 8 => exact hadamard.compiled
  | 9 => exact relation.compiled
  | 10 => exact accumulator.compiled
  | 11 => exact monomial.compiled
  | 12 => exact prefixMono.compiled
  | 13 => exact pair.compiled
  | 14 => exact batchPair.compiled
  | 15 => exact single.compiled
  | 16 => exact batchSingle.compiled
  | 17 => exact handoff.compiled
  | 18 => exact handoffs.compiled
  | 19 => exact key.compiled
  | 20 => exact keyBatch.compiled
  | 21 => exact lookup.compiled
  | 22 => exact stacked.compiled
  | 23 => exact algebra.compiled
  | 24 => exact stackedAlgebra.compiled
  | 25 => exact zero.compiled
  | 26 => exact packedRounds.compiled
  | 27 => exact packedVisits.compiled
  | 28 => exact round.compiled
  | 29 => exact zeroRounds.compiled
  | 30 => exact checks.compiled
  | 31 => exact callDirect.compiled
  | 32 => exact callBatch.compiled
  | 33 => exact callPrefix.compiled
  | 34 => exact callWired.compiled
  | 35 => exact plainEntry.compiled
  | 36 => exact liftEntry.compiled
  | 37 => exact profileHash.compiled
  | 38 => exact trustedParent.compiled
  | 39 => exact helper2.compiled
  | 40 => exact helper3.compiled
  | 41 => exact parentContexts.compiled
  | 42 => exact mainOracles.compiled
  | 43 => exact taus.compiled
  | 44 => exact rotationLoop.compiled
  | 45 => exact helper8.compiled
  | 46 => exact paramContexts.compiled
  | 47 => exact virtualBind.compiled
  | 48 => exact accBind.compiled
  | 49 => exact helper12.compiled
  | 50 => exact rotationStep.compiled
  | 51 => exact matrixPoint.compiled
  | 52 => exact helper15.compiled
  | 53 => exact helper16.compiled
  | 54 => exact helper17.compiled
  | 55 => exact helper18.compiled
  | 56 => exact helper19.compiled
  | 57 => exact helper20.compiled
  | 58 => exact inputBind.compiled
  | 59 => exact knownPoint.compiled
  | 60 => exact switchOracles.compiled
  | 61 => exact stackDigest.compiled
  | 62 => exact slotDigests.compiled
  | 63 => exact helper26.compiled
  | 64 => exact knownLoop.compiled
  | 65 => exact extractLoop.compiled
  | 66 => exact directPreflight.compiled
  | 67 => exact multChild.compiled
  | 68 => exact topProducts.compiled
  | 69 => exact startProducts.compiled
  | 70 => exact productLayers.compiled
  | 71 => exact lookupFinish.compiled
  | 72 => exact directUsed.compiled
  | 73 => exact helper36.compiled
  | 74 => exact helper37.compiled
  | 75 => exact helper38.compiled
  | 76 => exact stackedPreflight.compiled
  | 77 => exact stackedUsed.compiled
  | 78 => exact knownStep.compiled
  | 79 => exact extractStep.compiled
  | 80 => exact directIssue.compiled
  | 81 => exact lookupChild.compiled
  | 82 => exact repeatProducts.compiled
  | 83 => exact productLayer.compiled
  | 84 => exact helper47.compiled
  | 85 => exact helper48.compiled
  | 86 => exact stackedIssue.compiled
  | 87 => exact directBind.compiled
  | 88 => exact tupleDraw.compiled
  | 89 => exact productCubics.compiled
  | 90 => exact stackedBind.compiled
  | 91 => exact helper54.compiled
  | _+92 => exact v16.compiled

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
