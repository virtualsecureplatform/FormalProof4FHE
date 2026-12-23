import FormalProof4FHE.LWE.GSWOneCircularMaskTransportRectangleStack

/-! # Three simultaneous cutoffs for the signed response -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Shared
open Interaction Extrapolate Sides Prediction GSWSampling Tangent.Clique

variable {m n d : ℕ} (fit : d * (m*m) ≤ n) {q : ℕ} [NeZero q]
    (h : d ≤ n) (g : GSWGadget.Parameters q) (p : ℕ) (χ : ProbComp (ZMod q))
    (D : Observer g n p) (r t : ℕ)
local notation "M" => errorCount g n p
local notation "B" => Bits n × Bits n

noncomputable def term (w : B) :=
  amplitude g p χ D w * Sides.multiplier 1 r (touched fit false w.2) *
    Sides.multiplier 1 r (touched fit true w.1)

theorem outer_eq (W : Groups n) :
    outer fit g p χ D r W =
      ∑ w : B, term fit g p χ D r w * avoid (disagreement w) W := by
  rw [outer, general_residual 1 r _ (fun w ↦ amplitude g p χ D w * avoid (disagreement w) W)
    (fun w ↦ touched fit true w.1) (fun w ↦ touched fit false w.2) (expansion fit g p χ D W)]
  exact Finset.sum_congr rfl fun w _ ↦ by unfold term; ring

noncomputable def surviving :=
  ∑ w ∈ Finset.univ.filter (fun w : B ↦ r ≤ (touched fit true w.1).card ∧
      r ≤ (touched fit false w.2).card ∧ t ≤ (disagreement w).card),
    term fit g p χ D r w * Sides.multiplier d t (disagreement w)

theorem truncate (hr : r^2 ≤ m) (hn : d*t^2 ≤ n) :
    line t (fun i ↦ mean (outer fit g p χ D r) (node d t i)) =
      surviving fit g p χ D r t := by
  rw [funext (outer_eq fit g p χ D r)]
  simp_rw [mean_weighted (term fit g p χ D r) (fun w ↦ avoid (disagreement w))]
  rw [line_weighted t (term fit g p χ D r)
    (fun w i ↦ mean (avoid (disagreement w)) (node d t i))]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun w hw hh ↦ ?_
  simp only [Finset.mem_filter,hw,true_and,not_and,not_le] at hh
  change term fit g p χ D r w * Sides.multiplier d t (disagreement w) = 0
  have hu : 1*r^2 ≤ m := by simpa using hr
  by_cases hl : r ≤ (touched fit true w.1).card
  · by_cases hv : r ≤ (touched fit false w.2).card
    · rw [multiplier_zero _ _ hn _ (hh hl hv),mul_zero]
    rw [term,multiplier_zero _ _ hu _ (lt_of_not_ge hv),mul_zero,zero_mul,zero_mul]
  rw [term,multiplier_zero _ _ hu _ (lt_of_not_ge hl),mul_zero,zero_mul]

theorem bound (hr : r^2 ≤ m) (hp : 0 < r) (hn : d*t^2 ≤ n) :
    |Direct.curve g p χ D ∅ - -((-1:ℝ)^t * surviving fit g p χ D r t)| =
      (2 * (factor r : ℝ)^2 * factor t) * LearningWithErrors.realAdvantage (binary d M χ)
        (test fit h g p D r t) := by
  have he := identity fit h g p χ D r t hr hp hn
  rw [truncate fit g p χ D r t hr hn] at he
  have hu : (-1:ℝ)^t * (-1)^t = 1 := by rw [← mul_pow]; simp
  rw [advantage_eq_boolDistAdvantage, ← abs_of_nonneg (show 0 ≤ 2 * (factor r : ℝ)^2 *
    factor t by positivity)]
  change _ = |2 * (factor r : ℝ)^2 * factor t| * |delta
    (LearningWithErrors.distr (binary d M χ))
    (LearningWithErrors.uniformDistr (binary d M χ)) (test fit h g p D r t)|
  rw [← abs_mul, he, sub_neg_eq_add]
  have ha (x : ℝ) : |x| = |(-1:ℝ)^t * x| := by rw [abs_mul]; simp
  conv_rhs => rw [ha]
  rw [mul_add, ← mul_assoc ((-1:ℝ)^t) ((-1:ℝ)^t), hu, one_mul,add_comm]

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Shared
