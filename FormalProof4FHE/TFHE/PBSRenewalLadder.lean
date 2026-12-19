module
public import FormalProof4FHE.TFHE.PBSRenewalTable
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Renewal
open Triple.Dormant Energy
open Merge (added increase)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool) (d : ℕ)

/-- A bound on the running sum of first mergers after the first step.
This need only be checked on the range that affects a given prefix. -/
def running (g : ℕ) (h : ℝ) :=
  ∀ i < g, (∑ j ∈ Finset.range i, added rows t b d (j+1)) ≤ i*h

theorem by_step (g : ℕ) (h : ℝ) (he : ∀ j < g, added rows t b d (j+1) ≤ h) :
    running rows t b d g h := by
  intro i hi
  refine (Finset.sum_le_sum fun j hj => he j ((Finset.mem_range.mp hj).trans hi)).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

theorem up_to (g : ℕ) (h : ℝ) (hh : 0 ≤ h) (hf : running rows t b d g h) :
    increase rows t b d g ≤ g*8357 + (g:ℝ)^2*h/2 := by
  have hs (i : ℕ) (hi : i < g) :
      (∑ j ∈ Finset.range i, added rows t b d j) ≤ 8357 + (i:ℝ)*h := by
    cases i with
    | zero => norm_num
    | succ i =>
      rw [Finset.sum_range_succ',add_comm]
      refine add_le_add (Edge.first_gain rows t b d) ((hf i (by omega)).trans ?_)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hh
  have ht := Finset.sum_le_sum (s := Finset.range g) fun i hi => hs i (Finset.mem_range.mp hi)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.sum_mul] at ht
  refine ht.trans (add_le_add le_rfl ?_)
  have hx : 2 * ∑ i ∈ Finset.range g, (i:ℝ) = (g:ℝ)^2-g := by
    clear ht hs hf
    induction g with
    | zero => simp
    | succ g ih =>
      rw [Finset.sum_range_succ,mul_add,Nat.cast_succ]
      linarith
  have hg : 2 * ∑ i ∈ Finset.range g, (i:ℝ) ≤ (g:ℝ)^2 :=
    hx.le.trans (sub_le_self _ (Nat.cast_nonneg _))
  linarith only [mul_le_mul_of_nonneg_right hg hh]
end Circuit.Renewal
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
