module
public import FormalProof4FHE.HasteBoots.HayateJointLibraryLane

@[expose] public section
/-! Keep the shape guards before the per-coordinate execution.
Every d encountered by the worker belongs to the six-element basis. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateRustUllbc
open HayateSwitch.Source
open HayateDesign NativeFields
open HayateGoldSix (K)
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Library.JointVM (Inputs Work)
open Model (P Slot Atom stageAt fields digest round elements vector points pair)
set_option maxRecDepth 36000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1024

namespace Library.Release
variable {a : Setup} {j k : Fin 6} {n i d : ℕ} {w : Fin 1024}
    {c : Vectors.Claim w} {u : Vectors.Authentication}
    {h t : Cursor} {api : Backend} {f : Feed} {rest : SetupTail} {role : Bool}

namespace Lane

variable {p : Plan K}


def parallel (enc : Encoder p) (table : p.Message) (offset : ℕ)
    (ids : p.Draws) (xs : List K) (n : ℕ) :=
  (List.range n).all (execute (captured enc table offset ids xs))

theorem parallel_eq (enc : Encoder p) (table : p.Message) (offset : ℕ)
    (ids : p.Draws) (xs : List K) :
    parallel enc table offset ids xs 6 = Model.checkColumns enc table ids (xs.drop offset) 6 := by
  apply Bool.eq_iff_iff.mpr
  simp only [parallel,Model.checkColumns,List.all_eq_true]
  apply forall_congr'
  intro d
  apply forall_congr'
  intro hd
  have lt := List.mem_range.mp hd
  rw [dite_eq_left lt,worker enc table offset ids xs ⟨d,lt⟩]

def evaluate (n : ℕ) (cap : Slot a) : Option Bool :=
  match cap.field 3 with
  | .custom (.index j ids) =>
    if Model.stageKey (cap.field 1) = some j ∧ n = 6 ∧
        (elements (cap.field 0)).length = (P a j).k ∧
        Model.count (cap.field 2) ≤ (elements (cap.field 4)).length then
      let table := Rust.takeN (P a j).k 0 (elements (cap.field 0))
      some (parallel (encoding liveRoots a j) table (Model.count (cap.field 2)) ids
        (elements (cap.field 4)) n)
    else none
  | _ => none

theorem evaluate_eq (n : ℕ) (cap : Slot a) : evaluate n cap = Model.lanes n cap := by
  unfold evaluate Model.lanes
  cases cap.field 3 with
  | custom atom =>
    cases atom with
    | index j ids =>
      dsimp only
      split
      · rename_i h
        rw [h.2.1,parallel_eq]
      rfl
    | _ => rfl
  | _ => rfl

end Lane

end Library.Release

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
