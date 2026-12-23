module
public import FormalProof4FHE.TFHE.PBSFringeQuote
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Fringe
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable {d : ℕ} (Q : Margin.Quote d)

theorem growth {m : ℕ} (hm : m < 2652) :
    7*surcharge m ≤ 6*surcharge (m+1) := by
  have ho : offset m < 3 := Nat.mod_lt _ (by decide)
  unfold surcharge
  by_cases hh : offset m = 0
  · have hx : offset (m+1) = 2 := by unfold offset at *;omega
    have he : exponent m = exponent (m+1)+1 := by unfold exponent offset at *;omega
    rw [hh,hx,he,pow_succ]
    norm_num
    field_simp
    norm_num
  have ho' : offset (m+1)+1 = offset m := by unfold offset at *;omega
  have he : exponent m = exponent (m+1) := by unfold exponent offset at *;omega
  have hc : 7*(6-offset m) ≤ 6*(6-offset (m+1)) := by omega
  rw [he,←mul_assoc,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem successor {m : ℕ} (hm : m < 2652) :
    each Q m ≤ each Q (m+1) := by
  unfold each
  refine add_le_add le_rfl ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h₁ : (6:ℚ) * (max (m+1) 68 : ℕ) ≤ 7 * (max m 68 : ℕ) := by
    exact_mod_cast (show 6 * max (m+1) 68 ≤ 7 * max m 68 by omega)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (fee_nonneg m)
  have h₃ := mul_le_mul_of_nonneg_right (growth hm) (by positivity : (0:ℚ) ≤ (max m 68 : ℕ))
  linarith only [h₂,h₃]

theorem price_mono {l m : ℕ} (hl : l ≤ m) (hm : m ≤ 2652) :
    each Q l ≤ each Q m := by
  induction m, hl using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact (ih (by omega)).trans (successor Q (by omega))
end Circuit.Fringe
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
