module
public import FormalProof4FHE.HasteBoots.HayateSwitchShrinkResult
public import FormalProof4FHE.HasteBoots.HayateSwitchLinkedUpdate

@[expose] public section
/-! Link the residual fold to the extracted mutable receiver and chunk closures. -/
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


/-- The two schedules begin at stages 0 and 2. Both initially borrow
the caller's weights. Every stage reached through a fold owns its vector. -/
def owned (j : Fin 6) : Bool := decide (j ≠ 0 ∧ j ≠ 2)

theorem borrowed_top (a : Setup) (api : Backend) (f : Feed) (role : Bool) :
    owned (config a api f role).top = false := by
  cases role <;> rfl

theorem owned_next (a : Setup) (j k : Fin 6) (next : nextStage j = k)
    (size : (P a j).k = 2^(P a k).d * (P a k).k) : owned k = true := by
  subst k
  simp only [P,plan] at size
  fin_cases j <;> first | rfl | revert size; decide +kernel

theorem stage_k (a : Setup) (j : Fin 6) : (P a j).k = 2^(P a j).m := by
  simp only [P,plan]
  fin_cases j <;> decide +kernel

theorem stage_small (a : Setup) (j : Fin 6) : (P a j).k < 2^64 :=
  lt_of_le_of_lt (Orbit.stage_fits a j).length (Orbit.domain (Orbit.stage_fits a j))

def shrinkAt (a : Setup) (j k : Fin 6) (r : Residual Goldilocks (P a j))
    (n : ℕ) (g : Slot a) : Option (Slot a) :=
  if (P a j).k = 2^(P a k).d * (P a k).k then
    if (P a j).m = (P a k).m + (P a k).d then
      if n = (P a k).k then
        (Shrink.execute (P a k) r (Rust.takeN (P a k).d 0 (elements g))
          (owned j)).map fun u => .custom (.residual k u)
      else none
    else none
  else none

theorem shrinkAt_eq (a : Setup) (j k : Fin 6) (r : Residual Goldilocks (P a j))
    (n : ℕ) (g : Slot a) : shrinkAt a j k r n g = foldAt a j k r n g := by
  unfold shrinkAt foldAt
  split
  next size =>
    split
    next len =>
      rw [Shrink.execute_eq _ _ _ size len (stage_k a k) (stage_small a j)
        (stage_depth a k)]
      rfl
    · rfl
  · rfl

def shrink (r : Slot a) (n : ℕ) (g : Slot a) :=
  match r with
  | .custom (.residual j u) => shrinkAt a j (nextStage j) u n g
  | _ => none

theorem shrink_eq (r : Slot a) (n : ℕ) (g : Slot a) :
    shrink r n g = Model.fold r n g := by
  unfold shrink Model.fold
  split <;> simp only [shrinkAt_eq]

def shrinkWrite (c : Config a) (id : ℕ) (v : Slot a) (xs : List (Slot a))
    (s : Cursor) : Write a :=
  match id,xs with
  | 48,[.word n,g] => changeSlot s (shrink v n g)
  | _,_ => addWrite c id v xs s

theorem shrinkWrite_eq (c : Config a) (ok : FlatChannels c) : shrinkWrite c = Model.write c := by
  funext id v xs s
  unfold shrinkWrite
  rw [addWrite_eq _ ok]
  split
  · rw [shrink_eq]
    rfl
  · rfl

end Linked

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
