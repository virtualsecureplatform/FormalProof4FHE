module
public import FormalProof4FHE.HasteBoots.HayateSwitchOrbitLoop
public import FormalProof4FHE.HasteBoots.HayateSwitchOrbitTransform

@[expose] public section
/-! Every successful iteration contributes one term of the projected
linear form. The callback is evaluated on the unpermuted orbit. -/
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

namespace Orbit
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Model
variable {p : Plan K}
variable (q : Work p) {enc : Encoder p}
attribute [local irreducible] window

def Work.term (u : ℕ) :=
  if h : u < q.enc.width then q.enc.a q.i ⟨u,h⟩ * q.f (q.column u) else 0

def Work.prefix (n : ℕ) := q.f q.i + ∑ u ∈ range n, q.term u

theorem prefix_path (ok : Fits q.enc) (n : ℕ) (le : n ≤ q.enc.width) :
    Path q.initial (8+7*n) (q.loop n (q.prefix n)) := by
  induction n with
  | zero =>
    rw [Work.prefix,sum_range_zero,add_zero]
    exact (readWindow q ok).trans (beginLoop q)
  | succ n ih =>
    have step : q.prefix (n+1) =
        q.prefix n + q.enc.a q.i ⟨n,le⟩ * q.f (q.column n) := by
      rw [Work.prefix,Work.prefix,sum_range_succ,← add_assoc]
      rw [show q.term n = _ from dite_eq_left (show n < q.enc.width from le)]
    rw [step,Nat.mul_succ,← Nat.add_assoc]
    exact (ih (Nat.le_of_succ_le le)).trans (iteration q _ ok ⟨n,le⟩)

def count (v : V) : ℕ :=
  match (v.field 3).field 0 with
  | .word n => n - 1
  | _ => 0

def applyRow (v : V) (i : ℕ) (f : V) :=
  Code.evaluate sourceVM Code.applyRow (8+7*count v+4) [v,.word i,.pair f .empty]

theorem apply_eq (ok : Fits q.enc) :
    applyRow (view q.enc) q.i (vec q.f) = some (.custom (q.prefix q.enc.width)) := by
  have path := prefix_path q ok _ le_rfl
  have done := (exhausted q (q.prefix q.enc.width)).after path le_rfl
  obtain ⟨x,h,run,hx⟩ := done.use (o := .atBlock 0 (Code.args q.args ()))
    ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  rw [applyRow,sourceVM_eq]
  change Code.evaluate vm Code.applyRow (8+7*q.enc.width+4) q.args = _
  unfold Code.evaluate Code.eval Code.invoke
  rw [run,hx]
  rfl

def work (enc : Encoder p) (m : Fin p.k → Goldilocks) (i : p.Col) : Work p :=
  ⟨enc,orbit m enc.g,i⟩

theorem sum_eq (enc : Encoder p) (m : Fin p.k → Goldilocks) (i : p.Col) :
    (work enc m i).prefix enc.width = projected enc.g enc.a i m := by
  rw [Work.prefix,← Fin.sum_univ_eq_sum_range,projected,LinearMap.add_apply,LinearMap.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  rw [Work.term,dite_eq_left (show u.val < (work enc m i).enc.width from u.isLt),
    LinearMap.smul_apply,smul_eq_mul]
  rfl

def projectCall : ℕ → List V → Option V
  | 408,[v,.word i,cap] => applyRow v i (cap.field 0)
  | _,_ => none

def project (v f : V) (i : ℕ) :=
  Code.evaluate (Code.plain projectCall) Code.projectRow 2 [.pair v f,.pair (.word i) .empty]

theorem project_eq (ok : Fits enc) (m : Fin p.k → Goldilocks) (i : p.Col) :
    project (view enc) (vec (n := p.n) (orbit m enc.g)) i =
      some (.custom (projected enc.g enc.a i m)) := by
  let q := work enc m i
  let xs : List V := [.pair (view enc) (vec q.f),.pair (.word i) .empty]
  let b := Code.before (Code.plain projectCall) Code.projectRow 0 xs ()
  have step : Code.invoke (Code.plain projectCall) Code.projectRow 1 xs () =
      Code.resume 0 2 ((applyRow (view q.enc) q.i (vec q.f)).map (·,b)) := rfl
  change Code.evaluate (Code.plain projectCall) Code.projectRow 2 xs = _
  unfold Code.evaluate Code.eval
  rw [Code.invoke_add _ _ 1 1,step,apply_eq q ok,← sum_eq]
  rfl

end Orbit

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
