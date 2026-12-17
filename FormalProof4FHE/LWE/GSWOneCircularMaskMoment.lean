import FormalProof4FHE.LWE.GSWOneCircularMaskFamily
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Body-space second moment bound for arbitrary real-valued tests -/

open Matrix OracleComp
open scoped FormalProof4FHE BigOperators RealInnerProductSpace
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask
open Restriction GSWSelfKey Prediction

variable {q n m : ℕ} [NeZero q]
local notation "Mat" => Masks q n m
local notation "V" => (Fin m → ZMod q)
local notation "E" => EuclideanSpace ℝ V

theorem uniform (s : Bits n) (i : Fin n) (hs : s i = true) (F : V → ℝ) (v : V) :
    (𝔼 A : Mat, F (vecMul (binaryEmbed s) A + v)) = 𝔼 x, F x := by
  let L := fun A : Mat ↦ vecMul (binaryEmbed s : Fin n → ZMod q) A
  have he (x : V) : (𝔼 A : Mat, F (L A + v)) = 𝔼 A : Mat, F (L A + v + x) := by
    let U : Mat := fun j ↦ if j = i then x else 0
    have hu : L U = x := by
      funext j
      simp [L, vecMul, dotProduct, U, ite_apply, mul_ite, binaryEmbed, hs]
    symm
    refine Fintype.expect_equiv (Equiv.addRight U) _ _ fun A ↦ ?_
    unfold L at *
    rw [Equiv.coe_addRight, vecMul_add, hu, add_right_comm]
  have ha (A : Mat) : (𝔼 x, F (L A + v + x)) = 𝔼 x, F x :=
    Fintype.expect_equiv (Equiv.addLeft (L A + v)) _ _ fun _ ↦ rfl
  change (𝔼 A : Mat, F (L A + v)) = _
  refine (Finset.expect_const (Finset.univ_nonempty (α := V)) _).symm.trans ?_
  refine (Finset.expect_congr rfl fun x _ ↦ he x).trans ?_
  rw [Finset.expect_comm]
  simp_rw [ha, Finset.expect_const Finset.univ_nonempty]

variable (z : Bits n → Fin m → ZMod q)
  (hz : z (fun _ ↦ false) = 0)

include hz in
theorem diagonal (F : V → ℝ) (s : Bits n) :
    (𝔼 A : Mat, (contrast z F s A)^2) ≤ 4 * (𝔼 x, (F x)^2) := by
  by_cases h : s = fun _ ↦ false
  · subst s
    simp only [contrast, hz, add_zero, sub_self, zero_pow (by decide : 2 ≠ 0),
      Finset.expect_const Finset.univ_nonempty]
    exact mul_nonneg (by norm_num) (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have ht : s i = true := by simpa using hi
  let L := fun A : Mat ↦ vecMul (binaryEmbed s : Fin n → ZMod q) A
  have hu (v : V) : (𝔼 A, F (L A + v)^2) = 𝔼 x, F x ^ 2 :=
    uniform s i ht (fun x ↦ F x ^ 2) v
  refine (Finset.expect_le_expect (g := fun A ↦ 2 * F (L A + z s)^2 + 2 * F (L A + 0)^2)
    fun A _ ↦ ?_).trans_eq ?_
  · change (F (L A + z s) - F (L A))^2 ≤ _
    rw [add_zero]
    nlinarith [sq_nonneg (F (L A + z s) + F (L A))]
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect, hu, hu]
  ring

include hz in
theorem unit (x : E) (hx : ‖x‖ = 1) :
    (Fintype.card V : ℝ) * (𝔼 A : Mat, (offsetMean z x A)^2) ≤ 4 / (2:ℝ)^n := by
  have hs : ∑ i, (x i)^2 = 1 := by
    simpa [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs] using
      (show ‖x‖^2 = (1:ℝ) by rw [hx, one_pow])
  rw [energy]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Finset.expect_le Finset.univ_nonempty fun s _ ↦ diagonal z hz x s)
    (by positivity)) (by positivity)).trans_eq ?_
  rw [Fintype.expect_eq_sum_div_card, hs]
  have hc : (Fintype.card V : ℝ) ≠ 0 := by positivity
  field_simp

noncomputable def functional (A : Mat) : E →ₗ[ℝ] ℝ where
  toFun x := offsetMean z x A
  map_add' x y := by
    simp only [offsetMean, contrast, PiLp.add_apply, ← Finset.expect_add_distrib]
    refine Finset.expect_congr rfl fun _ _ ↦ ?_
    ring
  map_smul' c x := by
    simp only [offsetMean, contrast, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_sub, Finset.mul_expect]

variable (U : Submodule ℝ (EuclideanSpace ℝ (Fin m → ZMod q)))

include hz in
theorem subspace (X : Mat → U) (hX : ∀ A, ‖X A‖^2 ≤ (Fintype.card V : ℝ)) :
    (𝔼 A, functional z A (X A))^2 ≤ 4 * (Module.finrank ℝ U : ℝ) / (2:ℝ)^n := by
  let b := stdOrthonormalBasis ℝ U
  let L := fun A ↦ (functional z A).comp U.subtype
  let Y := fun A i ↦ (Fintype.card V : ℝ) * (L A (b i))^2
  have he (A : Mat) : (functional z A (X A))^2 ≤ ∑ i, Y A i := by
    change (L A (X A))^2 ≤ _
    conv_lhs => rw [← b.sum_repr' (X A), map_sum]
    simp only [map_smul, smul_eq_mul]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    rw [b.sum_sq_inner_right]
    unfold Y
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_right (hX A) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine (Tangent.mean_square _).trans ((Finset.expect_le_expect fun A _ ↦ he A).trans ?_)
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum (g := fun _ ↦ 4 / (2:ℝ)^n) fun i _ ↦ ?_).trans_eq ?_
  · unfold Y
    rw [← Finset.mul_expect]
    exact unit z hz (b i : E) (b.orthonormal.norm_eq_one i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end FormalProof4FHE.LWE.GSWOneCircular.Mask
