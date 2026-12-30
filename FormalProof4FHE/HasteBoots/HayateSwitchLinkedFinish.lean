module
public import FormalProof4FHE.HasteBoots.HayateSwitchFinishResult
public import FormalProof4FHE.HasteBoots.HayateSwitchLinkedExpand
public import FormalProof4FHE.HasteBoots.HayateSwitchLinkedShrink

@[expose] public section
/-! Read final weights by executing the extracted residual consumer and both map closure bodies. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Linked
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Model


theorem stage_bits (a : Setup) (j : Fin 6) : (P a j).m < 64 := by
  simp only [P,plan]
  fin_cases j <;> decide +kernel

def finishAt (a : Setup) (j : Fin 6) (r : Residual Goldilocks (P a j)) : Option (Slot a) :=
  (Finish.execute r (owned j)).map fun v => .custom (.weights (P a j).k v)

theorem finishAt_eq (a : Setup) (j : Fin 6) (r : Residual Goldilocks (P a j)) :
    finishAt a j r = some (.custom (.weights (P a j).k r.finish)) := by
  rw [finishAt,Finish.execute_eq _ _ (stage_k a j) (stage_bits a j)]
  rfl

def finishValue (x : Slot a) : Option (Slot a) :=
  match x with
  | .custom (.residual j r) => finishAt a j r
  | _ => none

theorem finishValue_eq (x : Slot a) : finishValue x = finishResidual x := by
  unfold finishValue finishResidual
  split <;> simp only [finishAt_eq]

def finishRead (api : Backend) (top : Fin 6) (id : ℕ) (xs : List (Slot a))
    (h : Cursor) : Read a :=
  match id,xs with
  | 37,[r] => (finishValue r).map (·,h)
  | _,_ => expandRead api top id xs h

theorem finishRead_eq (api : Backend) (top : Fin 6) :
    finishRead (a := a) api top = Model.read api top := by
  funext id xs h
  unfold finishRead
  rw [expandRead_eq]
  split
  · rw [finishValue_eq]
    rfl
  · rfl

end Linked

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
