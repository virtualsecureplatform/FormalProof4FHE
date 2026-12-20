module
public import FormalProof4FHE.TFHE.PBSHarmonicTariff
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Harmonic
open Triple.Dormant Transcript
variable {n : ℕ}
open scoped Classical

variable {Y D : Type} [Fintype Y] [Inhabited Y]

omit [Inhabited Y] in
theorem split_sum (g : Log (n+1) Y → ℝ) :
    (∑ y, g y) = ∑ y, ∑ z : Log n Y, g (Fin.cons y z) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Y)
  rw [← Fintype.sum_equiv e (fun z => g (e z)) g (fun _ => rfl),
    Fintype.sum_prod_type]
  rfl

omit [Fintype Y] [Inhabited Y] in
theorem subtree (R : Log (n+1) Y → Fin (n+1) → D) (h : Prior R) (y : Y) :
    Prior fun z : Log n Y => fun j => R (Fin.cons y z) j.succ := by
  intro z w j he
  apply h
  intro l
  refine Fin.cases ?_ (fun i hi => ?_) l
  · simp
  simp only [Fin.cons_succ]
  exact he i (Fin.succ_lt_succ_iff.mp hi)

/-- Costs may depend on the entire preceding history. Each local
bound is summed over the response at its own node. -/
theorem tree (R : Log n Y → Fin n → D) (C : Fin n → D → Y → ℝ) (r : Fin n → ℝ)
    (h : Prior R) (hn : ∀ j d y, 0 ≤ C j d y)
    (hr : ∀ j, 0 ≤ r j) (hc : ∀ j d, (∑ y, C j d y) ≤ r j) :
    (∑ y, ∏ j, C j (R y j) (y j)) ≤ ∏ j, r j := by
  induction n with
  | zero => simp
  | succ n ih =>
    let d := R (fun _ => default) 0
    have he (y : Log (n+1) Y) : R y 0 = d := h _ _ _ (by simp)
    rw [split_sum,Fin.prod_univ_succ]
    have hu (y : Y) := ih _ (fun j => C j.succ) (fun j => r j.succ)
      (subtree R h y) (fun j => hn j.succ) (fun j => hr j.succ) (fun j => hc j.succ)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hc 0 d)
      (Finset.prod_nonneg (fun _ _ => hr _)))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun y _ => ?_
    simp only [Fin.prod_univ_succ,he,Fin.cons_zero,Fin.cons_succ,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hu y) (hn _ _ _)
end Circuit.Harmonic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
