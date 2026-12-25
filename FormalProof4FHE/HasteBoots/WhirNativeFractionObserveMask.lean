module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionObserveChain

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionObserveMask
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirOtp (Memory)
open WhirForkVerifier (Wire Output beginChild stage inst verify)
open WhirAuxFork (Parent)
open WhirAuxWire (multFrame crossFrame)
open WhirAuxBatch (linTag foldTag betaTag)
open WhirSharedSumcheck (etaTag)
open WhirSharedPath (suffix)
open WhirForkExecution (Check next scalar)
open WhirMultiplicity (Lookup circuit publicData)
open WhirHonestLoop (Run join parts done pure_run)
open WhirHonestWire (wire)
open WhirGoldFour (K)
open WhirGroupSlots (Info fill empty)
open WhirHonestInitial (maskClaim)
open WhirHonestSource (mask)
open WhirHonestBase (maskRoot)
open InputIndexedOracle Filter Topology
open WhirSharedMachine (shared)
open WhirHonestAdaptivePlan (value)
open OracleProgram (Program)
open WhirMultiObserve (Seen)
open scoped Classical
noncomputable section

variable {A B : Type}

open WhirNativeFractionObserveStable (Stable program vector constant stream octets)

variable {n m k : ℕ} [NeZero k] (pr ctx : Digest) (spec : Parent → Lookup n m k)
    (p : Parent) (a b d : Memory) (seed : Wire k) (fuel : ℕ)
    (omega : K) (v : ℕ → K)

open WhirHonestMasked (update generate)

omit [NeZero k] in
theorem updates : Stable (fun w => WhirHonestMasked.update ctx seed w omega v) := by
  have root : Stable (fun w => maskRoot w ctx (mask omega v)) :=
    WhirNativeFractionObserveTree.root _ _ _
  intro w
  filter_upwards [root w] with u eq
  funext data beta
  simp only [WhirHonestMasked.update,eq]

theorem generated : Stable (fun w => WhirHonestMasked.generate pr ctx spec p a b d seed fuel w omega v) := by
  intro w
  filter_upwards [updates ctx seed omega v w] with u eq
  simp only [WhirHonestMasked.generate,eq]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionObserveMask
