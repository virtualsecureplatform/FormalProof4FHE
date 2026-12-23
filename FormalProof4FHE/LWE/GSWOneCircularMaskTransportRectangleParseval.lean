import FormalProof4FHE.LWE.GSWOneCircularMaskTransportRectangleExtract

/-! # One squared test controls all exact split sets after the two inner differences -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Paired.Energy
open Interaction GSWSampling Prediction Extrapolate Tangent Tangent.Clique Sides

variable {q l n m d : ℕ} [NeZero q] (e : Fin l ⊕ Fin l ≃ Fin n)
  (χ : ProbComp (ZMod q)) (fit : d * (m*m) ≤ n)
  (g : GSWGadget.Parameters q) (p : ℕ) (D : Observer g n p) (r : ℕ)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) l (errorCount g n p)

theorem parseval (hr : r^2 ≤ m) :
    (∑ x, (bucket e χ fit g p D r x)^2) ≤
      𝔼 a, 𝔼 y, (value e χ fit g p D r a y)^2 := by
  let f := value e χ fit g p D r
  let c (x a : Bits l) := (Parity.walsh x a : ℝ) *
    𝔼 y, (Parity.walsh x y : ℝ) * f a y
  have hc (x : Bits l) : (bucket e χ fit g p D r x)^2 ≤ 𝔼 a, (c x a)^2 := by
    rw [← extract e χ fit g p D r hr]
    exact Tangent.mean_square _
  refine (Finset.sum_le_sum fun x _ ↦ hc x).trans_eq ?_
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun a _ ↦ ?_
  have hu (x : Bits l) : (Parity.walsh x a : ℝ)^2 = 1 := by
    rcases Parity.unit x a with h | h <;> norm_num [h]
  simp only [c,mul_pow,hu,one_mul,Fintype.expect_eq_sum_div_card]
  exact SearchFiber.parseval (f a)

def pooled := Color.mix fun y ↦ Twin.check (grid e fit g p D r y)

theorem moment :
    (𝔼 a, 𝔼 y, (value e χ fit g p D r a y)^2) =
      (16 * (factor r : ℝ)^4) * delta (LearningWithErrors.distr (binary l (M+M) χ))
        (LearningWithErrors.uniformDistr (binary l (M+M) χ)) (pooled e fit g p D r) := by
  rw [pooled,Color.mix_delta,Finset.expect_comm]
  simp only [value,Twin.conditional_square,mul_pow,← Finset.mul_expect,div_eq_mul_inv,
    ← Finset.expect_mul]
  ring

theorem bound (hr : r^2 ≤ m) :
    (∑ x, (bucket e χ fit g p D r x)^2) ≤
      (16 * (factor r : ℝ)^4) * LearningWithErrors.realAdvantage (binary l (M+M) χ)
        (pooled e fit g p D r) := by
  refine (parseval e χ fit g p D r hr).trans ?_
  rw [moment,advantage_eq_boolDistAdvantage]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)

theorem regroup (hr : r^2 ≤ m) (t : ℕ) (ht : d*t^2 ≤ l) :
    surviving e fit g p χ D r t =
      ∑ x, bucket e χ fit g p D r x * Sides.multiplier d t (support x) := by
  rw [← truncate e fit g p χ D r t hr ht, funext (outer_eq e fit g p χ D r)]
  simp_rw [mean_weighted (Shared.term fit g p χ D r) (fun w ↦ avoid (splitPairs e w))]
  rw [line_weighted t (Shared.term fit g p χ D r) (fun w i ↦
    mean (avoid (splitPairs e w)) (node d t i))]
  rw [← Finset.sum_fiberwise _ (folded e)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [bucket,Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [← (Finset.mem_filter.mp hw).2, support_eq]
  rfl

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Paired.Energy
