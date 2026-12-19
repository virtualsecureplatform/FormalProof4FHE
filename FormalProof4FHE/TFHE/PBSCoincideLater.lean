module
public import FormalProof4FHE.TFHE.PBSCoincideSecond
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Coincide
open Triple.Dormant Double Fiber
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool) (d : ℕ)

/-- The first transition is already paid. Only first mergers strictly
after the second rotation state remain. -/
def later (g : ℕ) :=
  ∑ i ∈ Finset.range g, ∑ j ∈ Finset.range i, Merge.added rows t b d (j+1)

theorem omit_first (g : ℕ) :
    Merge.increase rows t b d (g+1) =
      g * Merge.added rows t b d 0 + later rows t b d g := by
  rw [Merge.increase,Finset.sum_range_succ',Finset.sum_range_zero,add_zero]
  simp only [Finset.sum_range_succ',Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact add_comm _ _

theorem price (g : ℕ) :
    Merge.increase rows t b d (g+1) ≤
      g * (35048945250:ℝ) + later rows t b d g := by
  rw [omit_first]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (first_gain rows t b d) (by positivity)) _

theorem chain42 (g : ℕ)
    (h : later rows t b 42 g ≤ 266287969565 + (g:ℝ) * 231239024315) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 42 (chain (g+2)))) ≤
      (g+2:ℕ)*(1/2^40) := by
  apply Merge.chain42
  rw [Nat.cast_succ]
  refine (price rows t b 42 g).trans ?_
  linarith only [h]

/-- Through three calls no later first merger can affect a decision. -/
theorem three :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 42 (chain 3))) ≤
      (3:ℝ)*(1/2^40) := by
  simpa only [show (1:ℕ)+2 = 3 by rfl,Nat.cast_ofNat] using chain42 rows t b 1 (by norm_num [later])
end Circuit.Coincide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
