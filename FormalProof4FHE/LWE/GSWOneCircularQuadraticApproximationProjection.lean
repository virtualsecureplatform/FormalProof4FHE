import FormalProof4FHE.LWE.GSWOneCircularQuadraticKernelSecurity

/-! # A low-norm row of the rank projection supplies translation weights -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.QuadraticApproximation
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open NativeBias (uniform_average iid_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open HelperEntropy (padding modulus_split high)
open LeftoverHash (binarySubsetSum)

open DifferencePrice (total)
open QuadraticSpace (embed square cross freshAt average)
open QuadraticEnergy (centered origin energy)
open QuadraticKernel (Coefficients normSq Fits Approximable)
open NativeSpan (mass applyRow matrix_kernel)
open ResponseEnergy (rate)
open ResponseRank (translates)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

section

variable {G Y : Type} [Fintype G] [AddCommGroup G] [Fintype Y] [AddCommGroup Y]
local notation "C" => (Fintype.card G:ℝ)

omit [AddCommGroup Y] in
theorem row (U : Matrix Y G ℝ) :
    ∃ (x : G) (p : G → ℝ), C * (∑ j, (p j)^2) ≤ U.rank ∧
      ∀ y, U y x = ∑ j, p j * U y j := by
  obtain ⟨P,hp,he⟩ := matrix_kernel U
  obtain ⟨x,hx,h⟩ := Finset.exists_min_image Finset.univ (fun x ↦ ∑ j, (P x j)^2)
    Finset.univ_nonempty
  refine ⟨x,P x,?_,fun y ↦ he y x⟩
  rw [← hp,NativeSpan.mass]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i hi ↦ h i hi)

theorem norm (x : G) (p : G → ℝ) :
    (𝔼 w, (C*p (x-w))^2) = C * ∑ j, (p j)^2 := by
  have he : (𝔼 w, (p (x-w))^2) = 𝔼 j, (p j)^2 :=
    Fintype.expect_equiv (Equiv.subLeft x) _ _ fun _ ↦ rfl
  simp only [mul_pow,← Finset.mul_expect,he]
  rw [Fintype.expect_eq_sum_div_card]
  have hc : C ≠ 0 := by positivity
  field_simp

omit [AddCommGroup G] in
theorem weight (p : G → ℝ) {r : ℕ} (h : C * (∑ j, (p j)^2) ≤ r) :
    (∑ j, |p j|) ≤ Real.sqrt r := by
  apply Real.le_sqrt_of_sq_le
  have he := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : G ↦ (1:ℝ)) (fun i ↦ |p i|)
  simp only [one_mul,one_pow,sq_abs,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at he
  exact he.trans h

omit [Fintype Y] in
theorem change (H : G →+ Y) (f : Y → ℝ) (x : G) (p : G → ℝ) (y : Y) :
    (𝔼 w, (C*p (x-w)) * f (y+H w)) = ∑ j, p j * f (y+H x-H j) := by
  calc
    _ = 𝔼 j, C * (p j * f (y+H x-H j)) := by
      refine Fintype.expect_equiv (Equiv.subLeft x) _ _ fun w ↦ ?_
      change _ = C * (p (x-w) * f (y+H x-H (x-w)))
      rw [mul_assoc,map_sub,sub_sub_eq_add_sub,add_right_comm,add_sub_cancel_right]
    _ = _ := by
      rw [← Finset.mul_expect,Fintype.expect_eq_sum_div_card]
      have hc : C ≠ 0 := by positivity
      field_simp

theorem approximate (H : G →+ Y) (f : Y → ℝ) (U : Matrix Y G ℝ) {δ : ℝ}
    (h : ∀ y x, |f (y-H x) - U y x| ≤ δ) :
    ∃ p : G → ℝ, (𝔼 w, (p w)^2) ≤ U.rank ∧
      ∀ y, |f y - 𝔼 w, p w * f (y+H w)| ≤ (1+Real.sqrt U.rank)*δ := by
  obtain ⟨x,p,hp,he⟩ := row U
  refine ⟨fun w ↦ C * p (x-w),by rw [norm]; exact hp,fun y ↦ ?_⟩
  rw [change H f x p y,add_mul,one_mul]
  have hx := h (y+H x) x
  rw [add_sub_cancel_right] at hx
  refine (abs_sub_le _ _ _).trans (add_le_add hx ?_)
  rw [he,← Finset.sum_sub_distrib]
  have hd := (abs_nonneg _).trans hx
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right (weight p hp) hd))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← mul_sub,abs_mul,abs_sub_comm (U _ _)]
  exact mul_le_mul_of_nonneg_left (h _ _) (abs_nonneg _)

end

end FormalProof4FHE.LWE.GSWOneCircular.QuadraticApproximation
