module
public import FormalProof4FHE.TFHE.PBSSignedChain
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Signed
open Double Triple.Dormant Fiber

set_option exponentiation.threshold 8192

variable (bits : Fin 1 → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem joint41 (m : ℕ) (hm : 1 ≤ m) (hn : m ≤ 2502) :
    (stockLaw rows 1).real (Set.ofPred (Aggregate.failed48 t bits (chain m))) ≤
      (m:ℝ)*(1/2^41) := by
  refine (Signed.chain_bound bits rows t m).trans ?_
  have hl : (1:ℝ) ≤ m := by exact_mod_cast hm
  by_cases hh : m ≤ 2500
  · have hp := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hh
    linarith
  have h₁ : (2500:ℝ) < m := by exact_mod_cast (lt_of_not_ge hh)
  have hp := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hn
  linarith

theorem joint40 (m : ℕ) (hm : 1 ≤ m) (hn : m ≤ 2513) :
    (stockLaw rows 1).real (Set.ofPred (Aggregate.failed48 t bits (chain m))) ≤
      (m:ℝ)*(1/2^40) := by
  by_cases hh : m ≤ 2502
  · exact (joint41 bits rows t m hm hh).trans
      (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))
  have h₁ : (2502:ℝ) < m := by exact_mod_cast (lt_of_not_ge hh)
  have hp := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hn
  refine (Signed.chain_bound bits rows t m).trans ?_
  linarith

theorem outputs (m : ℕ) (hn : m ≤ 2513) :
    (stockLaw rows 1).real (Set.ofPred (Layer.outputFailure bits t (chain m))) ≤
      (m:ℝ)*(1/2^40) := by
  cases m with
  | zero =>
    have he : Set.ofPred (Layer.outputFailure bits t (chain 0)) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro _ ⟨i,hi,_⟩
      exact Nat.not_lt_zero i hi
    simp [he]
  | succ m =>
    refine (measureReal_mono ?_).trans (joint40 bits rows t _ (by omega) hn)
    rintro v ⟨i,_,hi⟩
    exact ⟨i,fun h => hi ((Layer.word_iff _ _ _).mpr h)⟩

end Circuit.Signed
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
