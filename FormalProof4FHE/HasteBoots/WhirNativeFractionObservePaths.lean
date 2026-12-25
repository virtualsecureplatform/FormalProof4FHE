module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionObserveBasePath

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionObservePaths
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirGroupSlots (Table)
open WhirBatchBridge (Data)
open WhirSharedPath (Instance initialState)
open WhirHonestSource (Rows)
open WhirHonestInitial (mixed)
open WhirHonestShift (claimed table)
open WhirHonestStage (Result generate)
open WhirOodBinding (Edge Auxiliary put)
open WhirProofLoop (Proof shift responseAt startResponse challenges)
open WhirContinuation (endInput)
open WhirJointQueries (Nonce)
open WhirMultiProof (ext)
open InputIndexedOracle Filter Topology
open WhirSharedMachine (shared)
open WhirHonestAdaptivePlan (value)
open OracleProgram (Program)
open WhirMultiObserve (Seen)
open scoped Classical
noncomputable section

variable {A B : Type}

open WhirNativeFractionObserveStable (Stable program vector constant stream octets)

open WhirHonestChain (Setup path1 path2 path3 state1 state2 state3 row1 row2 row3)
variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (c : Setup)
    (x : Result 2) (y z : Result 3)

theorem base : Stable (fun w => path1 aux w c x) :=
  WhirNativeFractionObserveBasePath.opened _ _ _ _ _

theorem layerTwo : Stable (fun w => path2 aux w c x y) :=
  WhirNativeFractionObserveDraw.opened _ _ _ _ _

theorem layerThree : Stable (fun w => path3 aux w c x y z) :=
  WhirNativeFractionObserveDraw.opened _ _ _ _ _

theorem firstState : Stable (fun w => state1 aux w c x) := by
  intro w
  filter_upwards [base aux c x w] with v eq
  simp only [state1,eq]

theorem secondState : Stable (fun w => state2 aux w c x y) := by
  intro w
  filter_upwards [firstState aux c x w,layerTwo aux c x y w] with v eq root
  simp only [state2,eq,root]

theorem thirdState : Stable (fun w => state3 aux w c x y z) := by
  intro w
  filter_upwards [secondState aux c x y w,layerThree aux c x y z w] with v eq root
  simp only [state3,eq,root]

variable (r : WhirHonestExecute.Result 1) (n : Nonce)

theorem final : Stable (fun w => WhirFinalCode.proof aux.last.w (row3 c x y z)
    (challenges r.2) n w (endInput aux.last.profile z.out r.2) c.inst.commitments.ctx) :=
  WhirNativeFractionObserveBasePath.finalPath _ _ _ _

theorem body : Stable (fun w => WhirHonestChain.proof aux w c x y z r n) := by
  intro w
  filter_upwards [base aux c x w,layerTwo aux c x y w,layerThree aux c x y z w,
    final aux c x y z r n w] with _ a b d e
  simp only [WhirHonestChain.proof,a,b,d,e]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionObservePaths
