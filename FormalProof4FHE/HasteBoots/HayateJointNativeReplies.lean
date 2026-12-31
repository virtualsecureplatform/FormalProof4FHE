module
public import FormalProof4FHE.HasteBoots.HayateJointNativeSlices

@[expose] public section
/-! The point is serialized again in the projected seed.
Prove equality of the underlying words to preserve those bytes. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateDesign NativeFields
open HayateGoldSix (K)
open NativeRootMessage (Digest)
open Wire Wire.Replay
open HayateDeferredBytes (Layout Evaluations Transforms)
open HayatePayload (Stream)
open HayateStagePrefix (Size)
open HayateDeferredStages (stages)
open HayateDeferredParser (dimension)
open HayateDeferredLayout (Source)
open HayateProfiles (Tape)
open WhirProofBytes (Vec)
set_option maxRecDepth 36000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1024

namespace NativeBatch

variable {r t d n i : ℕ} {w : Fin 1024} {lift : Bool} {p : HayateReadRows.Plan r}
    {pf : Vectors.Proof}

open InputIndexedOracle (World)
open NativeTranscript (Transcript utf8 finishField)
open HayateRustChannel (Reader reply prompted request)
open HayateReply (Available)
open HayateQuantumFold (scalar)
open NativeFieldVector (State)
open HayateRustBatch (channel gamma rho variableAt)
variable {W : World} {s t' : Transcript} {as : List Sextic}
    {xs : List Reader} {j : ℕ} {ps : List (Sextic × Sextic)}


theorem reply_eq {a : InputIndexedOracle.Input} {u : HayateProfiles.Tape}
    {z : State} (seen : Available W (HayateFieldRequest.address s a 6) u)
    (read : HayateStreamField.read W s a 6 = some z) :
    reply z.values = sextic (scalar u) := by
  obtain ⟨len,_,h⟩ := HayateReply.sextic W s a seen read
  funext i
  apply Fin.ext
  change (reply z.values i).val = (HayateGoldSix.basis.equivFun (scalar u) i).val
  rw [h]
  simp only [reply,List.getElem?_eq_getElem (show i.val < z.values.length by omega),
    Option.getD_some]
  rfl

def available (W : World) (xs : List Reader) (raw : Fin n → HayateProfiles.Tape) :=
  ∀ (k : Fin n) x, xs[k.val]? = some x → Available W x.1 (raw k)

theorem answers (run : HayateRustBatch.Batch W j s ps as t' xs) {raw : Fin n → HayateProfiles.Tape}
    (size : n = ps.length) (safe : available W xs raw) :
    as = List.ofFn (fun k => sextic (scalar (raw k))) := by
  induction run generalizing n with
  | nil => subst n; rfl
  | @cons i s ps as t xs p z read tail ih =>
    cases n with
    | zero => cases size
    | succ n =>
      have h := safe 0 (request s channel i p,HayateFlow.receipt z) rfl
      have eq := reply_eq (s := prompted s channel i p) (a := utf8 channel.alpha) h read
      rw [List.ofFn_succ,eq]
      exact congrArg _ (ih (raw := Fin.tail raw) (Nat.succ.inj size)
        (fun k x e => safe k.succ x (by simpa using e)))

def variableCoins (raw : Fin (n+2) → HayateProfiles.Tape) (k : Fin n) := raw ⟨k.val+2, by omega⟩

theorem raw_answers {u : Input p} (v : Valid u pf) (raw : Fin (dim p+2) → HayateProfiles.Tape)
    (run : HayateRustBatch.Batch W 0 s pf.rounds.val as t' xs)
    (safe : available W xs (variableCoins raw)) : as = (rawPoint v raw).val := by
  rw [answers run v.rounds.symm safe,rawPoint]
  dsimp only [point]
  rw [List.map_ofFn]
  rfl

end NativeBatch

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
