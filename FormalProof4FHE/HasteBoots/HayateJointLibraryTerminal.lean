module
public import FormalProof4FHE.HasteBoots.HayateJointLibraryPoints

@[expose] public section
/-! The six basis-coordinate tests, weighted value check
and point loop are jointly equivalent to endTest. A successful
method returns the state of its input tape at this boundary. -/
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

open Model (Config)
variable {cfg : Config a} {b : Inputs (Atom a)} {v : View (P a j)}
    {x : Rust.Round} {layer : ℕ} {y : (P a j).Col → K} {ids : (P a j).Draws}
    {o : Outcome} {s r : Site (Atom a) Cursor}

variable {last : List Sextic}


def columnOK (v : View (P a j)) (last : List Sextic) (y : (P a j).Col → K) (ids : (P a j).Draws) :=
  Model.checkColumns (encoding liveRoots a j) (Rust.elems (P a j).k last) ids
    ((claimValues (v.sparse y) ids).drop (P a j).t) 6

theorem coordinates (stage : b.stage i = stageAt a j)
    (table : b.last = Model.fields last) (len : last.length = (P a j).k) :
    let q := Model.bundle v y ids
    (machine cfg).leads ⟨241,JointVM.finalData b i (tape h) q,h⟩
      ⟨251,(286,.flag (columnOK v last y ids))::JointVM.finalData b i (tape h) q,h⟩ := by
  intro q
  have lanes : Model.lanes 6 (cap b.last.cell (b.stage i).cell q.points.cell
      (.custom q.ids) q.values.cell) = some (columnOK v last y ids) := by
    have enough : (P a j).t ≤ (claimValues (v.sparse y) ids).length := by simp [claimValues]
    simp only [Model.lanes,cap,Cell.field,q,Model.bundle,stage,Model.key,table,Model.elements_fields,
      Model.elements_vector,List.length_map,len]
    simp only [Model.count,Model.points,ofList,Slice.cell,List.length_ofFn,enough,and_self,↓reduceIte]
    rfl
  have step := JointVM.coordinates (service cfg) b h i (tape h) q
  apply step.pass (y := (.flag (columnOK v last y ids),h))
  change (Lane.evaluate 6 (cap b.last.cell (b.stage i).cell q.points.cell
      (.custom q.ids) q.values.cell)).map (fun b => (Cell.flag b,h)) = _
  rw [Lane.evaluate_eq,lanes]
  rfl

theorem terminal (stage : b.stage i = stageAt a j)
    (table : b.last = Model.fields last) (len : last.length = (P a j).k) (z : Slot a) :
    realizes cfg (assembled b i v y ids h z .absent)
      (if v.endTest (encoding liveRoots a j) y ids (Rust.elems (P a j).k last)
       then .done h else .reject) := by
  let q := Model.bundle v y ids
  let good := columnOK v last y ids
  have start := (weigh (cfg := cfg) (v := v) (ids := ids) (y := y) (i := i) (h := h) table len z).trans
    ((check_points table len).lead (coordinates stage table len))
  intro d t
  have lastOK := JointVM.final_return (service cfg) b h i (tape h) q good (Model.digest d) t
  have eq := start.agree (fun _ => lastOK)
  refine eq.change ?_
  have match_digest : (tape (a := a) h).field 0 = Model.digest d ↔ d = h.state := by
    change Model.digest (a := a) h.state = Model.digest d ↔ _
    simp [Model.digest,eq_comm]
  have cond : v.endTest (encoding liveRoots a j) y ids (Rust.elems (P a j).k last) ↔
      dot v.residual.finish (Rust.elems (P a j).k last) = v.value ∧
      (∀ l, equalAt v last l) ∧ good = true := by
    rw [View.endTest]
    exact and_congr Iff.rfl (and_congr Iff.rfl (Model.columns_iff _ _ ids v y).symm)
  rw [match_digest]
  by_cases same : h = t
  · subst t
    simp only [cond,and_assoc,and_true]
    split <;> simp_all only [reduceCtorEq,and_true] <;> tauto
  simp [same]
  split
  · intro mismatch
    exact (same (Outcome.done.inj mismatch)).elim
  intro mismatch
  cases mismatch

end Library.Release

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
