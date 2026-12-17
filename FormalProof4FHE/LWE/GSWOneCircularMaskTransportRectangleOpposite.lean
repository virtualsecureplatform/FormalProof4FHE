import FormalProof4FHE.LWE.GSWOneCircularMaskTransportRectangleParityPad

/-! # Complementary Walsh projections from two overlapping resamplings -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Paired.Energy.Top
open Interaction Prediction Parity GSWSampling Tangent Tangent.Clique Extrapolate
variable {l : ℕ}
local notation "B" => Bits l

theorem character (V : Groups l) (a x : B) :
    (𝔼 z, (walsh x (replace V a z) : ℝ)) =
      (walsh x a : ℝ) * Sides.avoid (support x) V := by
  have he : Shared.disagreement (x,emptyBits) = support x := by
    ext i
    rw [Shared.disagreement, support, Finset.mem_filter,Finset.mem_filter]
    simp [emptyBits]
  have hx : combine x emptyBits = x := by funext i; simp [combine,emptyBits]
  simpa only [he,hx] using average_xor V a (x,emptyBits)

theorem opposite (W : Groups l) (a x : B) :
    (𝔼 y, (parity a : ℝ) * parity (replace W a y) * walsh x (replace W a y)) =
      (walsh x a : ℝ) * Sides.avoid (support x)ᶜ W := by
  have he : Shared.disagreement ((fun _ ↦ true),x) = (support x)ᶜ := by
    ext i
    rw [Shared.disagreement,Finset.mem_filter,Finset.mem_compl,support,Finset.mem_filter]
    simp only [Finset.mem_univ,true_and]
    cases x i <;> decide
  have ht := average_xor W a ((fun _ ↦ true),x)
  simp only [he,← Shared.product] at ht
  have hu : (parity a : ℝ) * parity a = 1 := by
    rcases Parity.unit (fun _ ↦ true) a with h | h <;> norm_num [parity,h]
  unfold parity at *
  simp only [mul_assoc,← Finset.mul_expect]
  rw [ht,← mul_assoc,← mul_assoc,hu,one_mul]

theorem project (W V : Groups l) (a x : B) (c : ℝ) :
    (𝔼 y, 𝔼 z, (parity a : ℝ) * parity (replace W a y) *
      ((walsh x (replace V (replace W a y) z) : ℝ) * walsh x a * c)) =
      c * Sides.avoid (support x) V * Sides.avoid (support x)ᶜ W := by
  have hu : (walsh x a : ℝ) * walsh x a = 1 := by
    rcases Parity.unit x a with h | h <;> norm_num [h]
  simp only [← Finset.mul_expect,← Finset.expect_mul,character]
  simp only [← mul_assoc,← Finset.expect_mul,opposite]
  linear_combination (c * Sides.avoid (support x) V * Sides.avoid (support x)ᶜ W) * hu

variable {q m n d : ℕ} [NeZero q] (e : Fin l ⊕ Fin l ≃ Fin n) (χ : ProbComp (ZMod q))
    (fit : d * (m*m) ≤ n) (g : GSWGadget.Parameters q) (p : ℕ) (D : Observer g n p) (r : ℕ)

noncomputable def responseAt (W V : Groups l) :=
  𝔼 a, 𝔼 y, 𝔼 z, (parity a : ℝ) * parity (replace W a y) *
    value e χ fit g p D r a (replace V (replace W a y) z)

theorem formula (hr : r^2 ≤ m) (W V : Groups l) :
    responseAt e χ fit g p D r W V =
      ∑ x, bucket e χ fit g p D r x * Sides.avoid (support x) V * Sides.avoid (support x)ᶜ W := by
  simp only [responseAt,Energy.expansion e χ fit g p D r hr,Finset.mul_sum,
    Finset.expect_sum_comm]
  simp_rw [project]
  simp only [← Finset.expect_mul,coeffAt,diagonal]
  rw [← Finset.sum_fiberwise _ (folded e)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [bucket,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [(Finset.mem_filter.mp hw).2]
  rfl

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Paired.Energy.Top
