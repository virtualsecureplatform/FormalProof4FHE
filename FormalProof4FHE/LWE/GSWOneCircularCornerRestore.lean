import FormalProof4FHE.LWE.GSWOneCircularCornerFamily
import FormalProof4FHE.LWE.GSWOneCircularColorTest

/-! # Signed simulation of prescribed pivots by valid four-entry tables -/

open OracleComp
open scoped FormalProof4FHE BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Corner
open Extrapolate Orbit

abbrev Word := Bool × Bool

variable {q d : ℕ} [NeZero q]

def row (a r : ZMod q) : Word → ZMod q :=
  fun t ↦ if t.1 then (if t.2 then 1 - 2*a - r else r) else a

def other (a : ZMod q) := 1 - 3*a

omit [NeZero q] in
theorem ok (a r : ZMod q) :
    row a r (false,false) + row a r (false,true) + row a r (true,false) +
      row a r (true,true) = 1 := by simp [row]; ring

theorem identity (f : ZMod q → ℝ) (a : ZMod q) :
    2 * f a = 2 * (𝔼 t, f (row a a t)) +
      (𝔼 r, 𝔼 t, f (row a r t)) - (𝔼 r, 𝔼 t, f (row (other a) r t)) := by
  have hr (b r : ZMod q) :
      (𝔼 t, f (row b r t)) = (2*f b + f r + f (1-2*b-r))/4 := by
    simp [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, row]
    ring
  have hu (b : ZMod q) : (𝔼 r, f (1-2*b-r)) = 𝔼 r, f r :=
    Fintype.expect_equiv (Equiv.subLeft (1-2*b)) _ _ fun _ ↦ rfl
  have hav (b : ZMod q) : (𝔼 r, 𝔼 t, f (row b r t)) =
      (2*f b + (𝔼 r, f r) + (𝔼 r, f r))/4 := by
    simp_rw [hr, div_eq_mul_inv]
    rw [← Finset.expect_mul, Finset.expect_add_distrib, Finset.expect_add_distrib,
      Finset.expect_const Finset.univ_nonempty, hu]
  rw [hav, hav, hr, show 1-2*a-a = other a by unfold other; ring]
  ring

def changeAt (i : Triangle.Index d) (t : Word) : Equiv.Perm (Tape d) where
  toFun w j := if j = i then move t (w j) else w j
  invFun w j := if j = i then move t (w j) else w j
  left_inv w := by funext j; by_cases h : j = i <;> simp [h, move]
  right_inv w := by funext j; by_cases h : j = i <;> simp [h, move]

def rotateWord (w : Word) : Equiv.Perm Word where
  toFun t := move t w
  invFun t := move t w
  left_inv t := by simp [move]
  right_inv t := by simp [move]

noncomputable def avg (f : Pivots q d → ℝ) (T : Table q d) :=
  𝔼 w, f (base T w)

omit [NeZero q] in
theorem refresh (f : Pivots q d → ℝ) (T : Table q d) (i : Triangle.Index d)
    (R : Word → ZMod q) :
    avg f (Function.update T i R) =
      𝔼 w, 𝔼 t, f (Function.update (base T w) i (R t)) := by
  let F := fun w ↦ f (base (Function.update T i R) w)
  have ha (t : Word) : avg f (Function.update T i R) = 𝔼 w, F (changeAt i t w) :=
    Fintype.expect_equiv (changeAt i t).symm _ _ fun w ↦ by simp [F]
  rw [← Finset.expect_const (s := Finset.univ) (ι := Word) Finset.univ_nonempty
    (avg f (Function.update T i R))]
  conv_lhs => arg 2; ext t; rw [ha t]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun w _ ↦ Fintype.expect_equiv (rotateWord (w i)) _ _ fun t ↦ ?_
  unfold F
  congr 1
  funext j
  by_cases h : j = i <;> simp [base, h, changeAt, rotateWord]

theorem step (f : Pivots q d → ℝ) (T : Table q d) (i : Triangle.Index d)
    (a : ZMod q) (ha : T i = fun _ ↦ a) :
    2 * avg f T = 2 * avg f (Function.update T i (row a a)) +
      (𝔼 r, avg f (Function.update T i (row a r))) -
      (𝔼 r, avg f (Function.update T i (row (other a) r))) := by
  have hh : avg f T = 𝔼 w, f (Function.update (base T w) i a) := by
    refine Finset.expect_congr rfl fun w _ ↦ ?_
    rw [show a = base T w i from (congrFun ha (w i)).symm, Function.update_eq_self]
  rw [hh]
  simp_rw [refresh]
  conv_rhs =>
    lhs; rhs; rw [Finset.expect_comm]
  conv_rhs => rhs; rw [Finset.expect_comm]
  rw [Finset.mul_expect, Finset.mul_expect, ← Finset.expect_add_distrib,
    ← Finset.expect_sub_distrib]
  exact Finset.expect_congr rfl fun w _ ↦ identity (fun z ↦ f (Function.update (base T w) i z)) a

end FormalProof4FHE.LWE.GSWOneCircular.Corner
