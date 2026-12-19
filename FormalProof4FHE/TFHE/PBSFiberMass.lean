module
public import FormalProof4FHE.TFHE.PBSFiberAngle
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Fiber
open Double Triple.Dormant

section
variable {α β ι : Type} [Fintype α] [Fintype ι]

def mass (f : α → β) (z : β) := 𝔼 x, flag (f x = z)

theorem pair_mass (f : α → β) (S : Finset β) :
    ∑ z ∈ S, (mass f z)^2 ≤ 𝔼 y, 𝔼 x, flag (f x = f y) := by
  classical
  simp only [mass,sq,Finset.mul_expect,Finset.expect_mul]
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_le_expect
  intro y _
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_le_expect
  intro x _
  by_cases hy : f y ∈ S
  · rw [Finset.sum_eq_single (f y)]
    · rw [flag_true rfl,mul_one]
    · intro z _ hz
      rw [flag_false (Ne.symm hz),mul_zero]
    exact fun hn => (hn hy).elim
  refine le_trans (le_of_eq (Finset.sum_eq_zero ?_)) (flag_nonneg _)
  intro z hz
  rw [flag_false (show ¬ f y = z from fun h => hy (h.symm ▸ hz)),mul_zero]

theorem hits (f : α → β) (t : ι → β) [DecidableEq β] :
    (𝔼 x, flag (∃ i, f x = t i)) ≤ ∑ z ∈ Finset.univ.image t, mass f z := by
  unfold mass
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_le_expect
  intro x _
  by_cases h : ∃ i, f x = t i
  · rw [flag_true h]
    obtain ⟨i,hi⟩ := h
    exact (flag_true hi).symm.le.trans (Finset.single_le_sum (f := fun z => flag (f x = z))
      (fun _ _ => flag_nonneg _) (Finset.mem_image_of_mem t (Finset.mem_univ i)))
  rw [flag_false h]
  exact Finset.sum_nonneg fun _ _ => flag_nonneg _

/-- A list chosen with full knowledge of the fixed table. Repeated
targets only count once in the sum of squares. -/
theorem list_mass (f : α → β) (t : ι → β) (k : ℝ) (hk : 0 ≤ k) :
    2*k * (𝔼 x, flag (∃ i, f x = t i)) ≤
    (Fintype.card ι:ℝ)*k^2 + 𝔼 y, 𝔼 x, flag (f x = f y) := by
  classical
  let S := Finset.univ.image t
  refine (mul_le_mul_of_nonneg_left (hits f t) (by positivity : 0 ≤ 2*k)).trans ?_
  rw [Finset.mul_sum]
  have h (z : β) : 2*k*mass f z ≤ k^2 + (mass f z)^2 := by
    nlinarith [sq_nonneg (k - mass f z)]
  refine (Finset.sum_le_sum (s := S) fun z _ => h z).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  have hc : S.card ≤ Fintype.card ι := Finset.card_image_le.trans (by rw [Finset.card_univ])
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _))
    (pair_mass f S)

end

end Circuit.Fiber
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
