import FormalProof4FHE.LWE.GSWOneCircularExteriorProbe

/-! # Isolating the signed contribution of unusually concentrated parity correlations -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Exterior
open Prediction BoundedMoment

variable {q d m : ℕ} [NeZero q] (hm : m ≤ d) (a : ℕ) (χ : ProbComp (ZMod q))
  (K : Table q d → ProbComp Bool) (h L : ℕ) [NeZero L]
  (F : Bits (d-m) → Table q d → ProbComp (Table q d)) (B : ℕ)

local notation "C" => Query.correlation a K h L
local notation "X" => Query.joint a χ d

noncomputable def exceptional (x : Bits d × Table q d) : ℝ :=
  if B * square hm a K h L F (remove a m x) < (C x)^2 then C x else 0

noncomputable def signed := expectation X (exceptional hm a K h L F B)

theorem ordinary_sq (x : Bits d × Table q d) :
    (C x - exceptional hm a K h L F B x)^2 ≤ B * square hm a K h L F (remove a m x) := by
  unfold exceptional
  split
  · rw [sub_self, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
  · rw [sub_zero]; exact le_of_not_gt (by assumption)

theorem gap :
    (expectation X C - signed hm a χ K h L F B)^2 ≤ B * energy hm a χ K h L F := by
  have he : expectation X C - signed hm a χ K h L F B =
      expectation X (fun x ↦ C x - exceptional hm a K h L F B x) := by
    simp only [signed, expectation, mul_sub, Finset.sum_sub_distrib]
  rw [he]
  refine (Query.jensen _ _).trans ?_
  unfold energy sample
  rw [expectation_map, ← expectation_const_mul]
  exact Span.mono_E _ (ordinary_sq hm a K h L F B)

theorem compare :
    |High.predictionBias a χ K h L - |signed hm a χ K h L F B| / 2| ≤
      Real.sqrt (B * energy hm a χ K h L F) := by
  have hg := gap hm a χ K h L F B
  have he : High.predictionBias a χ K h L = |expectation X C| / 2 := by
    rw [Query.correlation_eq, High.predictionBias]
    conv_rhs => arg 2; rw [← abs_of_pos (by norm_num : (0:ℝ) < 2)]
    rw [← abs_div]
    congr 1
    ring
  have hs := Real.sqrt_le_sqrt hg
  rw [Real.sqrt_sq_eq_abs] at hs
  rw [he, ← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [(abs_abs_sub_abs_le (expectation X C) (signed hm a χ K h L F B)).trans hs,
    Real.sqrt_nonneg (B * energy hm a χ K h L F)]

end FormalProof4FHE.LWE.GSWOneCircular.Exterior
