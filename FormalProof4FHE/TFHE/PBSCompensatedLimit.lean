module
public import FormalProof4FHE.TFHE.PBSCompensatedBlock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Compensated
open Triple.Dormant Energy
open Circuit.Dyadic (Rate tilt maskUnit bodyUnit bodyCost mask_pos body_positive price)
open Spectral (powerOf)
open Margin (size weight)
def envelope (a : Row stock → Poly) : ℕ := ⌊119/40 + size a/931000⌋₊

theorem envelope_le (a : Row stock → Poly) :
    (envelope a:ℝ) ≤ 119/40 + size a/931000 :=
  Nat.floor_le (add_nonneg (by norm_num) (div_nonneg (Margin.nonneg _) (by norm_num)))

theorem square (a b : Row stock → Poly) (hb : size b ≤ 2336*2^62) :
    (Spectral.factor * Spectral.total a b)^2 ≤ 10*size a/931000 := by
  rw [mul_pow]
  refine (mul_le_mul (pow_le_pow_left₀ Spectral.factor_bounds.1 Spectral.factor_bounds.2 2)
    ((Margin.paired a b).trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hb (by norm_num : (0:ℝ) ≤ 1024))
      (div_nonneg (Margin.nonneg a) (by norm_num)))) (sq_nonneg _) (by positivity)).trans ?_
  linarith only [Margin.nonneg a]

theorem integer (m : ℕ) : (m:ℝ)^2 + 30 ≥ 11*m := by
  have h : 0 ≤ ((m:ℝ)-5)*(m-6) := by
    rcases (show m ≤ 5 ∨ 6 ≤ m by omega) with hm|hm
    · have he : (m:ℝ) ≤ 5 := by exact_mod_cast hm
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have he : (6:ℝ) ≤ m := by exact_mod_cast hm
    exact mul_nonneg (by linarith) (by linarith)
  linarith only [h]

/-- A supporting line through the two integer errors 5 and 6.
The linear term is paid with the actual squared digit norm. -/
theorem bound (a b : Row stock → Poly) (hb : size b ≤ 2336*2^62)
    (e : ℤ) (he : |(e:ℝ)| ≤ Spectral.allowance a b) :
    |e| ≤ (envelope a:ℤ) := by
  suffices h : e.natAbs ≤ envelope a by simpa using Int.ofNat_le.mpr h
  rw [envelope,Nat.le_floor_iff (add_nonneg (by norm_num)
    (div_nonneg (Margin.nonneg _) (by norm_num)))]
  have hu : (e.natAbs:ℝ) - 1/2 ≤ Spectral.factor * Spectral.total a b := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    unfold Spectral.allowance at he
    linarith
  by_cases hn : (e.natAbs:ℝ) - 1/2 ≤ 0
  · linarith only [hn,Margin.nonneg a]
  have hp := (pow_le_pow_left₀ (le_of_not_ge hn) hu 2).trans (square a b hb)
  linarith only [hp,integer e.natAbs]
end Circuit.Compensated
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
