module
public import FormalProof4FHE.HasteBoots.HayateSwitchUpdateResult
public import FormalProof4FHE.HasteBoots.HayateSwitchLinkedLanes

@[expose] public section
/-! Dispatch residual updates to the extracted add and powers bodies.
The coefficient-vector length and projected plan are fixed by the stage. -/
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


def inputsAt (a : Setup) (j : Fin 6) (b : Slot a)
    (ids : (P a j).Draws) (β : (P a j).Coeff ids) : Accum.Input (P a j) :=
  ⟨encoding liveRoots a j,matrix (b.field 1) (P a j).t (P a j).m,ids,β⟩

theorem point_room (a : Setup) (j : Fin 6) : (P a j).t+1 < 2^64 := by
  change (stage j).samples+1 < 2^64
  fin_cases j <;> decide +kernel

def updateAt (a : Setup) (j : Fin 6) (r : Residual Goldilocks (P a j)) (b : Slot a)
    (ids : (P a j).Draws) (β : (P a j).Coeff ids) : Option (Slot a) :=
  (Accum.Update.execute (inputsAt a j b ids β) r).map fun v =>
    .custom (.residual j v)

theorem updateAt_eq (a : Setup) (j : Fin 6) (r : Residual Goldilocks (P a j)) (b : Slot a)
    (ids : (P a j).Draws) (β : (P a j).Coeff ids) :
    updateAt a j r b ids β = some (.custom (.residual j (addAt a j r b ids β))) := by
  rw [updateAt,Accum.Update.execute_eq _ _ (Orbit.stage_fits a j) (point_room a j)]
  rfl

def update (r b code β : Slot a) : Option (Slot a) :=
  match r,β with
  | .custom (.residual l u),.custom (.coeff j ids bs) =>
    if h : l = j then
      if code = (stageAt a j).cell.field 0 ∧ b.field 2 = .custom (.index j ids) then
        updateAt a j (h ▸ u) b ids bs
      else none
    else none
  | _,_ => none

theorem update_eq (r b code β : Slot a) :
    update r b code β = Model.add r b code β := by
  unfold update Model.add
  split <;> simp only [updateAt_eq]

def addWrite (c : Config a) (id : ℕ) (v : Slot a) (xs : List (Slot a))
    (s : Cursor) : Write a :=
  match id,xs with
  | 39,[b,code,β] => changeSlot s (update v b code β)
  | _,_ => laneWrite c id v xs s

theorem addWrite_eq (c : Config a) (ok : FlatChannels c) : addWrite c = Model.write c := by
  funext id v xs s
  unfold addWrite
  rw [laneWrite_eq _ ok]
  split
  · rw [update_eq]
    rfl
  · rfl

end Linked

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
