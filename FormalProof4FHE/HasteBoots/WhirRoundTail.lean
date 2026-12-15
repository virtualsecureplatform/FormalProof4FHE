module
public import FormalProof4FHE.HasteBoots.WhirRoundCompletion
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirRoundTail
open InputIndexedOracle MeasureTheory
open WhirPowRetries (miss any_seed)
open WhirRoundCompletion (exception)
noncomputable section

theorem batch (b : ℕ) (grind : b = 17 ∨ b = 18) :
    miss b ^ (2^b : ℕ) ≤ 1000 / 2718 := by
  have finite : miss b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  rw [← ENNReal.toReal_le_toReal (ENNReal.pow_ne_top finite) (by finiteness),
    ENNReal.toReal_pow,miss,ENNReal.toReal_sub_of_le (WhirSearchWork.small_rate b grind).le
      ENNReal.one_ne_top]
  have h := Real.one_sub_div_pow_le_exp_neg (n := 2^b) (t := 1)
    (by exact_mod_cast Nat.one_le_pow b 2 (by decide))
  have e : Real.exp (-1) ≤ 1000 / 2718 := by
    rw [Real.exp_neg,← one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  simpa using h.trans e

theorem per_difficulty (b k n : ℕ) (grind : b = 17 ∨ b = 18)
    (fit : 2^b * k ≤ 2^64)
    (size : (256 : ℚ)^32 * (1000 / 2718)^k ≤ 1 / 2^n) :
    law (any_seed b (2^b * k)) ≤ 1 / 2^n := by
  refine (WhirPowRetries.uniform b grind _ fit).trans ?_
  rw [pow_mul]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le (batch b grind) k)
    zero_le).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  have r : (256 : ℝ)^32 * (1000 / 2718)^k ≤ 1 / 2^n := by
    have c := (Rat.cast_le (K := ℝ)).mpr size
    push_cast at c
    exact c
  simpa using r

def exhausted (k : ℕ) := any_seed 17 (2^17 * k) ∪ any_seed 18 (2^18 * k)

theorem both (k n : ℕ) (fit : 2^18 * k ≤ 2^64)
    (size : (256 : ℚ)^32 * (1000 / 2718)^k ≤ 1 / 2^(n+1)) :
    law (exhausted k) ≤ 1 / 2^n := by
  have h := per_difficulty 17 k _ (.inl rfl) (by omega) size
  have g := per_difficulty 18 k _ (.inr rfl) fit size
  refine (measure_union_le _ _).trans ((add_le_add h g).trans ?_)
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add]
  simp only [ENNReal.toReal_div,ENNReal.toReal_pow,ENNReal.toReal_one,ENNReal.toReal_ofNat]
  rw [pow_succ]
  field_simp
  norm_num

theorem shorter : law (exhausted 267) ≤ 1 / 2^128 :=
  both 267 128 (by decide) (by decide +kernel)

theorem sharp : law exception ≤ 1 / 2^298 :=
  both 385 298 (by decide) (by decide +kernel)

end
end FormalProof4FHE.HasteBoots.WhirRoundTail
