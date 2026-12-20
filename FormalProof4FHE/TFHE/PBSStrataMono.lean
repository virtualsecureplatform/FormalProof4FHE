module
public import FormalProof4FHE.TFHE.PBSStrataPrefix
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Strata
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable {d : ℕ} (Q : Margin.Quote d)

theorem price_mono : Monotone (each Q) := by
  intro l m h
  rw [each,each]
  refine add_le_add le_rfl ?_
  have hh : exponent m ≤ exponent l := Nat.div_le_div_right (Nat.sub_le_sub_left h 2634)
  rcases hh.eq_or_lt with he|he
  · have hi : offset m ≤ offset l := by unfold exponent at he;unfold offset;omega
    rw [←he]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_left hi 6)) (by positivity)
  have hl : 6-offset l ≤ 6 := Nat.sub_le _ _
  have hm : 3 ≤ 6-offset m := by unfold offset;omega
  have hd := one_div_le_one_div_of_le (by positivity : (0:ℚ) < 2^(exponent m+1))
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) he)
  refine (mul_le_mul (Nat.cast_le.mpr hl) hd (by positivity) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity))
  rw [pow_succ]
  push_cast
  exact le_of_eq (by ring)

theorem cost_mono : Monotone (cost Q) := by
  intro l m h
  exact mul_le_mul (Nat.cast_le.mpr h) (price_mono Q h) (pos Q l) (by positivity)
end Circuit.Strata
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
