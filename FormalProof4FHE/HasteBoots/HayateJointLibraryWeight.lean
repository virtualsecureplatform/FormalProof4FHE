module
public import FormalProof4FHE.HasteBoots.HayateJointLibrarySpec

@[expose] public section
/-! The residual dot product is the first terminal guard.
A failure takes the cleanup path. A match preserves the current
cursor and enters the point loop. -/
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

open Model (Config bundle scalar)
variable {cfg : Config a} {b : Inputs (Atom a)} {v : View (P a j)}
    {x : Rust.Round} {layer : ℕ} {y : (P a j).Col → K} {ids : (P a j).Draws}
    {o : Outcome} {s r : Site (Atom a) Cursor}

variable {last : List Sextic}


def testing (b : Inputs (Atom a)) (i n : ℕ) (v : View (P a j)) (y : (P a j).Col → K)
    (ids : (P a j).Draws) (h : Cursor) : Site (Atom a) Cursor :=
  ⟨234,JointVM.checking b i n (tape h) (Model.bundle v y ids),h⟩

def state (v : View (P a j)) (mix : Atom a) (h : Cursor) : Work (Atom a) :=
  ⟨tape h,(Model.points v.pts).cell,mix,Model.scalar v.value,.custom (.residual j v.residual)⟩

def assembled (b : Inputs (Atom a)) (i : ℕ) (v : View (P a j)) (y : (P a j).Col → K)
    (ids : (P a j).Draws) (h : Cursor) (z child : Slot a) : Site (Atom a) Cursor :=
  ⟨193,(state v (.rows _ v.rows) h).claims b i z child (Model.bundle v y ids).cell,h⟩

theorem weigh (table : b.last = Model.fields last) (len : last.length = (P a j).k) (z : Slot a) :
    (machine cfg).guard (assembled b i v y ids h z .absent)
      (dot v.residual.finish (Rust.elems (P a j).k last) = v.value)
      (testing b i 0 v y ids h) := by
  let q := Model.bundle v y ids
  let r : Atom a := Atom.weights (P a j).k v.residual.finish
  let val := dot v.residual.finish (Rust.elems (P a j).k last)
  have first := JointVM.finish_point (service cfg) b h i q (state v (.rows _ v.rows) h) z
  have firstEq : (service cfg).read 192 [.custom (.residual j v.residual)] h =
      some (.custom r,h) := rfl
  have dotEq : (service cfg).read 171 [.custom r,b.last.cell] h =
      some (Model.scalar val,h) := by
    rw [table]
    change (Model.dotExt (.custom (.weights _ v.residual.finish))
      (Model.fields (a := a) last).cell).map (·,h) = _
    rw [Model.weight_run (j := j) _ _ len]
    rfl
  have ne : (service cfg).read 34 [Model.scalar val,q.value] h =
      some (.flag (decide (val ≠ v.value)),h) := rfl
  have step := ((first.pass firstEq).trans
    ((JointVM.final_dot (service cfg) b h i (tape h) q r).pass dotEq)).trans
      ((JointVM.final_ne (service cfg) b h i (tape h) q (Model.scalar val)).pass ne)
  refine step.guard ?_
  change (machine cfg).guard ⟨212,(244,.flag (decide (val ≠ v.value)))::
    JointVM.finalData b i (tape h) q,h⟩ (val = v.value) _
  constructor
  · intro eq
    rw [decide_eq_false (not_not.mpr eq)]
    exact JointVM.points_start _ _ _ _ _ _
  intro diff
  rw [decide_eq_true diff]
  exact JointVM.false_claim _ _ _ _ _ _

end Library.Release

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
