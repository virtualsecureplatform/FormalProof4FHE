import FormalProof4FHE.LWE.GSWOneCircularMaskTransportRectangleParitySpectrum

/-! # Restricting the remainder by the number of pairs split by the disagreement set -/

open OracleComp
open scoped FormalProof4FHE BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Paired
open Prediction Interaction Extrapolate Sides GSWSampling Tangent.Clique

variable {m n d l : ℕ} (e : Fin l ⊕ Fin l ≃ Fin n) (fit : d * (m*m) ≤ n) {q : ℕ} [NeZero q]
    (h : d ≤ n) (g : GSWGadget.Parameters q) (p : ℕ) (χ : ProbComp (ZMod q))
    (D : Observer g n p) (r t : ℕ)
local notation "M" => errorCount g n p
local notation "X" => LearningWithErrors.distr (binary d M χ)
local notation "Y" => LearningWithErrors.uniformDistr (binary d M χ)

def inner (W : Groups l) :=
  runGrid r (Shared.full r (fun S T : Groups m ↦ Extrapolate.signed 0
    (padded e h g p D W (strip fit true S) (strip fit false T)) (base h g p D)))

def test := runLine t (Shared.stack d t (challenge fit h g p D r) (inner e fit h g p D r))

noncomputable def outer (W : Groups l) := Sides.residual 1 r (face e fit g p χ D W)

theorem identity (hr : r^2 ≤ m) (hp : 0 < r) (hn : d*t^2 ≤ l) :
    2 * (factor r : ℝ)^2 * factor t * delta X Y (test e fit h g p D r t) =
      line t (fun i ↦ mean (outer e fit g p χ D r) (node d t i)) +
        (-1:ℝ)^t * Direct.curve g p χ D ∅ := by
  refine Shared.stack_delta X Y d t hn _ _ _ _ _ ?_ ?_
  · have he : face e fit g p χ D ∅ = surface fit g p χ D := by
      funext U V
      exact empty e g p χ D _ _
    rw [outer,he]
    exact grid_eq r X Y (surface fit g p χ D) _ (compareAt fit h g p D) hr hp
      (fun V ↦ on_axis g p χ D _ _ (.inl (by simp [strip])))
      (fun U ↦ on_axis g p χ D _ _ (.inr (by simp [strip])))
      (fun U V hu hv ↦ by
        rw [compareAt,delta_signed,single_eq h g p χ D _ _ (common fit U V hu hv),surface]
        ring)
  intro W hw
  unfold inner outer
  refine Shared.full_delta X Y r _ hr _ fun U V ↦ ?_
  rw [delta_signed,padded_eq e h g p χ D W _ _ hw,face]
  ring

local notation "B" => Bits n × Bits n

theorem outer_eq (W : Groups l) :
    outer e fit g p χ D r W =
      ∑ w : B, Shared.term fit g p χ D r w * avoid (splitPairs e w) W := by
  rw [outer, general_residual 1 r _ (fun w ↦ amplitude g p χ D w * avoid (splitPairs e w) W)
    (fun w ↦ touched fit true w.1) (fun w ↦ touched fit false w.2) (expansion e fit g p χ D W)]
  exact Finset.sum_congr rfl fun w _ ↦ by unfold Shared.term; ring

noncomputable def surviving :=
  ∑ w ∈ Finset.univ.filter (fun w : B ↦ r ≤ (touched fit true w.1).card ∧
      r ≤ (touched fit false w.2).card ∧ t ≤ (splitPairs e w).card),
    Shared.term fit g p χ D r w * Sides.multiplier d t (splitPairs e w)

theorem truncate (hr : r^2 ≤ m) (hn : d*t^2 ≤ l) :
    line t (fun i ↦ mean (outer e fit g p χ D r) (node d t i)) =
      surviving e fit g p χ D r t := by
  rw [funext (outer_eq e fit g p χ D r)]
  simp_rw [mean_weighted (Shared.term fit g p χ D r) (fun w ↦ avoid (splitPairs e w))]
  rw [line_weighted t (Shared.term fit g p χ D r)
    (fun w i ↦ mean (avoid (splitPairs e w)) (node d t i))]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun w hw hh ↦ ?_
  simp only [Finset.mem_filter,hw,true_and,not_and,not_le] at hh
  change Shared.term fit g p χ D r w * Sides.multiplier d t (splitPairs e w) = 0
  have hu : 1*r^2 ≤ m := by simpa using hr
  by_cases hl : r ≤ (touched fit true w.1).card
  · by_cases hv : r ≤ (touched fit false w.2).card
    · rw [multiplier_zero _ _ hn _ (hh hl hv),mul_zero]
    rw [Shared.term,multiplier_zero _ _ hu _ (lt_of_not_ge hv),mul_zero,zero_mul,zero_mul]
  rw [Shared.term,multiplier_zero _ _ hu _ (lt_of_not_ge hl),mul_zero,zero_mul]

theorem bound (hr : r^2 ≤ m) (hp : 0 < r) (hn : d*t^2 ≤ l) :
    |Direct.curve g p χ D ∅ - -((-1:ℝ)^t * surviving e fit g p χ D r t)| =
      (2 * (factor r : ℝ)^2 * factor t) * LearningWithErrors.realAdvantage (binary d M χ)
        (test e fit h g p D r t) := by
  have he := identity e fit h g p χ D r t hr hp hn
  rw [truncate e fit g p χ D r t hr hn] at he
  have hu : (-1:ℝ)^t * (-1)^t = 1 := by rw [← mul_pow]; simp
  rw [advantage_eq_boolDistAdvantage, ← abs_of_nonneg (show 0 ≤ 2 * (factor r : ℝ)^2 *
    factor t by positivity)]
  change _ = |2 * (factor r : ℝ)^2 * factor t| * |delta
    (LearningWithErrors.distr (binary d M χ))
    (LearningWithErrors.uniformDistr (binary d M χ)) (test e fit h g p D r t)|
  rw [← abs_mul, he, sub_neg_eq_add]
  have ha (x : ℝ) : |x| = |(-1:ℝ)^t * x| := by rw [abs_mul]; simp
  conv_rhs => rw [ha]
  rw [mul_add, ← mul_assoc ((-1:ℝ)^t) ((-1:ℝ)^t), hu, one_mul,add_comm]

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Paired
