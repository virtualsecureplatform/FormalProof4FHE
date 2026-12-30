module
public import FormalProof4FHE.HasteBoots.HayateSwitchOrbitEncode
public import FormalProof4FHE.HasteBoots.HayateSwitchLinkedIndices

@[expose] public section
/-! The terminal all call runs all three release closures and
the projected encoder on their captured data.
The range, message length and suffix bounds are established on both
directions of the verifier correspondence. -/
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


abbrev Encoders (a : Setup) := (i : Fin 6) → Lanes.Encode (P a i)

def terminal (enc : Encoders a) (n : ℕ) (cap : Slot a) : Option Bool :=
  match cap.field 3 with
  | .custom (.index j ids) =>
    if stageKey (cap.field 1) = some j ∧ n = 6 ∧
        (elements (cap.field 0)).length = (P a j).k ∧
        Model.count (cap.field 2) ≤ (elements (cap.field 4)).length then
      Lanes.run (Lanes.captured (encoding liveRoots a j) ids (elements (cap.field 0))
        (elements (cap.field 4)) (Model.count (cap.field 2))) (enc j) n
    else none
  | _ => none

theorem terminal_eq (enc : Encoders a)
    (ok : ∀ j, Lanes.law (enc j) (encoding liveRoots a j)) (n : ℕ) (cap : Slot a) :
    terminal enc n cap = Model.lanes n cap := by
  unfold terminal Model.lanes
  cases cap.field 3 <;> try rfl
  rename_i z
  cases z <;> try rfl
  rename_i j ids
  dsimp only
  split
  · rename_i h
    exact Lanes.run_eq (Lanes.captured (encoding liveRoots a j) ids
      (elements (cap.field 0)) (elements (cap.field 4)) (Model.count (cap.field 2)))
      (ok j) h.2.2.2 h.2.1.le
  · rfl

def laneWrite (c : Config a) (id : ℕ) (v : Slot a) (xs : List (Slot a))
    (s : Cursor) : Write a :=
  match id,xs with
  | 51,[cap] =>
    match v.field 0,v.field 1 with
    | .word 0,.word n =>
      (terminal (fun i => Orbit.encode (P a i)) n cap).map fun b => (.flag b,v,s)
    | _,_ => none
  | _,_ => challengeWrite c id v xs s

theorem laneWrite_eq (c : Config a) (ok : FlatChannels c) :
    laneWrite c = Model.write c := by
  funext id v xs s
  unfold laneWrite
  rw [challengeWrite_eq _ ok]
  split
  · rename_i cap
    have eq := fun n => terminal_eq (a := a) (fun i => Orbit.encode (P a i))
      (fun i => Orbit.encode_law (Orbit.stage_fits a i) (Dif.stage_supported i)) n cap
    simp only [eq]
    rfl
  · rfl

end Linked

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
