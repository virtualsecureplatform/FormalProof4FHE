import FormalProof4FHE.LWE.GSWOneCircularGridMomentsExpansion

/-! # The first unresolved digit uses one bit per subset of size r+1 -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.GridMoments

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters

open AffineRelations (terms point IsRelation)
open RelationNoise (coefficient)
open ParityGrid (Layout parity entry padded at_slot belongs seed code_eq)
open Finsupp (linearCombination)

section

variable {n d r : ℕ}
local notation "Cells" => Finset (Fin d)
local notation "Key" => Bits n
local notation "Pos" => Fin n

def layer (r : ℕ) (M : Cells → ℤ) (U : Cells) : ℤ :=
  ∑ T ∈ U.powerset, if T.card = r+1 then M T % 2 else 0

theorem congruent (t : ℕ) (a : Bool) (m : ℤ) :
    (2:ℤ)^(t+1) ∣ sign a * ((-2:ℤ)^t * m) - 2^t * (m%2) := by
  have ha : sign a ≡ 1 [ZMOD 2] := by cases a <;> decide
  have hb : (-1:ℤ)^t ≡ 1 [ZMOD 2] := by
    simpa only [one_pow] using (show (-1:ℤ) ≡ 1 [ZMOD 2] by decide).pow t
  have hc : m % 2 ≡ m [ZMOD 2] := by simp [Int.ModEq]
  have hh : (2:ℤ) ∣ sign a * ((-1)^t * m) - m%2 := by
    apply Int.modEq_iff_dvd.mp
    have he := ha.mul (hb.mul hc.symm)
    simpa using he.symm
  rw [neg_pow,pow_succ]
  convert mul_dvd_mul_left ((2:ℤ)^t) hh using 1
  ring

theorem term (hr : 1 ≤ r) (T : Cells) (a : Bool) (m : ℤ) :
    (2:ℤ)^r ∣ sign a * (if r < T.card then (-2:ℤ)^(T.card-2) * m else 0) -
      2^(r-1) * (if T.card = r+1 then m%2 else 0) := by
  by_cases he : T.card = r+1
  · rw [ite_eq_left (show r < T.card by omega),ite_eq_left he,show T.card-2 = r-1 by omega]
    simpa only [Nat.sub_add_cancel hr] using congruent (r-1) a m
  rw [ite_eq_right he,mul_zero,sub_zero]
  split
  next ht =>
    rw [neg_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega)) _) _) _
  rw [mul_zero]
  exact dvd_zero _

theorem leading (ι : Layout n d r) (l : Key) (hr : 1 ≤ r)
    (M : Cells → ℤ) (i j : Pos) :
    (2:ℤ)^r ∣ table ι l M i j - 2^(r-1) * layer r M (supportAt ι i j) := by
  rw [table,residual,layer,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun T _ ↦ term hr T _ _

end

end FormalProof4FHE.LWE.GSWOneCircular.GridMoments
