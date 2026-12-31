module
public import FormalProof4FHE.HasteBoots.HayateJointLibraryWeight

@[expose] public section
/-! The terminal zip compares one evaluation for every
out-of-domain point. Extra values belong to the sampled columns. -/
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


def equalAt (v : View (P a j)) (last : List Sextic) (l : Fin (P a j).t) :=
  View.atPoint (p := P a j) (v.pts l) (Rust.elems (P a j).k last) =
    collapse v.rows v.answers l

theorem one_point (table : b.last = Model.fields last) (len : last.length = (P a j).k)
    (l : Fin (P a j).t) :
    (machine cfg).guard (testing b i l v y ids h)
      (equalAt v last l) (testing b i (l.val+1) v y ids h) := by
  let q := Model.bundle v y ids
  let val := View.atPoint (p := P a j) (v.pts l) (Rust.elems (P a j).k last)
  let pt : Slice (Atom a) := Model.coords (v.pts l)
  let target := collapse v.rows v.answers l
  let r : Atom a := .rows _ (v.pts l)
  have get := JointVM.take_point (service cfg) b h i l.val (tape h) q
    (by rw [show q.count = _ from Model.bundle_count v y ids]; exact l.isLt)
  have item : q.item l = .pair pt.cell (Model.scalar target) := by
    rw [Bundle.item]
    exact congrArg₂ Cell.pair (Model.coord_at v.pts l) (Model.bundle_values v y ids l)
  rw [item] at get
  have expEq : (service cfg).read 202 [pt.cell] h = some (.custom r,h) :=
    Model.expand_coords _ _ (Model.stage_dimension a j)
  have dotEq : (service cfg).read 171 [.custom r,b.last.cell] h =
      some (Model.scalar val,h) := by
    rw [table]
    change (Model.dotExt (.custom (.rows _ (v.pts l))) (Model.fields (a := a) last).cell).map (·,h) = _
    rw [Model.point_run (j := j) _ _ len]
    rfl
  have ne : (service cfg).read 34 [Model.scalar val,Model.scalar target] h =
      some (.flag (decide (val ≠ target)),h) := rfl
  have exp := (JointVM.point_expand (service cfg) b h i (l.val+1) (tape h) q pt (.scalar target)).pass expEq
  have dot := (JointVM.point_dot (service cfg) b h i (l.val+1) (tape h) q r (.scalar target)).pass dotEq
  have cmp := (JointVM.point_ne (service cfg) b h i (l.val+1) (tape h) q
    (Model.scalar val) (.scalar target)).pass ne
  refine (get.trans (exp.trans (dot.trans cmp))).guard ?_
  change (machine cfg).guard ⟨263,(271,.flag (decide (val ≠ target)))::
    JointVM.checking b i (l.val+1) (tape h) q,h⟩ (val = target) _
  constructor
  · intro eq
    rw [decide_eq_false (not_not.mpr eq)]
    exact JointVM.point_loop _ _ _ _ _ _ _
  intro diff
  rw [decide_eq_true diff]
  exact JointVM.wrong_point _ _ _ _ _ _ _

theorem points_through (table : b.last = Model.fields last) (len : last.length = (P a j).k)
    (n : ℕ) (small : n ≤ (P a j).t) :
    (machine cfg).guard (testing b i 0 v y ids h)
      (∀ l : Fin (P a j).t, l.val < n → equalAt v last l) (testing b i n v y ids h) := by
  induction n with
  | zero =>
    refine ⟨fun _ => ?_,fun bad => (bad fun l lt => by omega).elim⟩
    exact Code.path 0 (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  | succ n ih =>
    refine ((ih (by omega)).trans (one_point table len ⟨n,small⟩)).change ?_
    constructor
    · rintro ⟨prev,now⟩ l lt
      by_cases eq : l.val = n
      · rw [show l = ⟨n,small⟩ from Fin.ext eq]; exact now
      exact prev l (by omega)
    exact fun all => ⟨fun l lt => all l (by omega),all ⟨n,small⟩ (Nat.lt_succ_self _)⟩

theorem check_points (table : b.last = Model.fields last) (len : last.length = (P a j).k) :
    (machine cfg).guard (testing b i 0 v y ids h)
      (∀ l, equalAt v last l) ⟨241,JointVM.finalData b i (tape h) (Model.bundle v y ids),h⟩ := by
  have endAt := JointVM.end_points (service cfg) b h i (tape h) (Model.bundle v y ids)
  rw [Model.bundle_count] at endAt
  refine ((points_through (v := v) table len _ le_rfl).lead endAt).change ?_
  exact ⟨fun all l => all l l.isLt,fun all l _ => all l⟩

end Library.Release

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
