import FormalProof4FHE.LWE.GSWOneCircularNativeBiasConditional

/-! # Elementary estimates for the sum of absolute Walsh coefficients -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeBias
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy
open NativeHints
open NativeAux

open Switch.Slice (coefficient)
open Parity (walsh flipBy)
variable {n : ℕ}

theorem constant_norm (a : ℝ) :
    normOne (fun _ : Bits n ↦ a) = |a| := by
  let z : Bits n := fun _ ↦ false
  have hz (s : Bits n) : (walsh s z : ℝ) = 1 := by
    simp [walsh,z,Parity.bitSign]
  have he (w : Bits n) : coefficient (fun _ ↦ a) w = if w = z then a else 0 := by
    have hw := SearchFiber.orthogonal w z
    simp only [hz,mul_one] at hw
    simp only [coefficient,Fintype.expect_eq_sum_div_card,NativeSpan.walsh_swap w,
      ← Finset.sum_mul,hw]
    split <;> simp
  simp only [normOne,he]
  rw [Finset.sum_eq_single z]
  · simp
  · intro w _ hw; simp [hw]
  · simp

theorem shift_coefficient (f : Bits n → ℝ) (t w : Bits n) :
    coefficient (fun s ↦ f (Parity.combine t s)) w = (walsh w t : ℝ) * coefficient f w := by
  rw [coefficient,coefficient,Finset.mul_expect]
  apply Fintype.expect_equiv (flipBy t)
  intro s
  change _ = (walsh w t : ℝ) * (walsh w (Parity.combine t s) * f (Parity.combine t s))
  rw [character,← mul_assoc,← mul_assoc,← sq,NativeSpan.walsh_sq,one_mul]

theorem shift_norm (f : Bits n → ℝ) (t : Bits n) :
    normOne (fun s ↦ f (Parity.combine t s)) = normOne f := by
  unfold normOne
  apply Finset.sum_congr rfl
  intro w _
  rw [shift_coefficient,abs_mul]
  rcases Parity.unit w t with he|he <;> simp [he]

theorem scale_norm (f : Bits n → ℝ) (a : ℝ) :
    normOne (fun s ↦ a * f s) = |a| * normOne f := by
  have he (w) : coefficient (fun s ↦ a * f s) w = a * coefficient f w := by
    simp only [coefficient,Finset.mul_expect]
    exact Finset.expect_congr rfl fun _ _ ↦ by ring
  simp only [normOne,he,abs_mul,Finset.mul_sum]

theorem add_norm (f g : Bits n → ℝ) :
    normOne (fun s ↦ f s + g s) ≤ normOne f + normOne g := by
  simp only [normOne,coefficient,mul_add,Finset.expect_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ ↦ abs_add_le _ _

theorem product_norm (f : Bits n → ℝ) (z : Bits n) :
    normOne (fun s ↦ (walsh z s : ℝ) * f s) = normOne f := by
  simp only [normOne,NativeSpan.coefficient_shift]
  exact Equiv.sum_comp (flipBy z) (fun w ↦ |coefficient f w|)

theorem restrict_norm (f : Bits n → ℝ) (z : Bits n) (b : ℤ) (hb : b = 1 ∨ b = -1) :
    normOne (fun s ↦ if walsh z s = b then f s else 0) ≤ normOne f := by
  have he : (fun s ↦ if walsh z s = b then f s else (0:ℝ)) =
      (fun s ↦ (1/2:ℝ) * (f s + (b:ℝ) * ((walsh z s : ℝ) * f s))) := by
    funext s
    rcases hb with rfl|rfl <;> rcases Parity.unit z s with h|h <;> norm_num [h] <;> ring
  rw [he,scale_norm]
  refine (mul_le_mul_of_nonneg_left (add_norm _ _) (abs_nonneg _)).trans ?_
  rw [scale_norm,product_norm]
  rcases hb with rfl|rfl <;> norm_num <;> linarith

theorem sum_norm {I : Type} (J : Finset I) (f : I → Bits n → ℝ) :
    normOne (fun s ↦ ∑ i ∈ J, f i s) ≤ ∑ i ∈ J, normOne (f i) := by
  induction J using Finset.induction_on with
  | empty => simp [constant_norm]
  | @insert i J hi ih =>
    simp only [Finset.sum_insert hi]
    exact (add_norm _ _).trans (add_le_add le_rfl ih)

theorem multiply_norm (f g : Bits n → ℝ) :
    normOne (fun s ↦ f s * g s) ≤ normOne f * normOne g := by
  have he (s : Bits n) : f s * g s =
      ∑ z, coefficient f z * ((walsh z s : ℝ) * g s) := by
    rw [← Switch.Slice.inversion f s,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [he]
  refine (sum_norm _ _).trans ?_
  simp only [scale_norm,product_norm]
  simp only [normOne,Finset.sum_mul,le_refl]

theorem mixture_norm {I : Type} [Fintype I] (μ : ProbComp I) (f : I → Bits n → ℝ) :
    normOne (fun s ↦ BoundedMoment.expectation μ (fun i ↦ f i s)) ≤
      BoundedMoment.expectation μ (fun i ↦ normOne (f i)) := by
  unfold BoundedMoment.expectation
  refine (sum_norm _ _).trans ?_
  simp only [scale_norm,abs_of_nonneg ENNReal.toReal_nonneg,le_refl]

end FormalProof4FHE.LWE.GSWOneCircular.NativeBias
