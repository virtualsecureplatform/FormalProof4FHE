import FormalProof4FHE.LWE.GSWOneCircularDirectPolar

/-! # Orthogonality of body shifts on a common uniform mask matrix -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask
open Restriction GSWSelfKey Prediction

variable {q n m : ℕ} [NeZero q]
local notation "Mat" => Masks q n m

variable (z : Bits n → Fin m → ZMod q) (F : (Fin m → ZMod q) → ℝ)

noncomputable def contrast (z : Bits n → Fin m → ZMod q) (F : (Fin m → ZMod q) → ℝ) (s : Bits n) (A : Mat) : ℝ :=
  F (vecMul (binaryEmbed s : Fin n → ZMod q) A + z s) - F (vecMul (binaryEmbed s : Fin n → ZMod q) A)

theorem row (s t : Bits n) (i : Fin n) (hs : s i = true) (ht : t i = false) :
    (𝔼 A : Mat, contrast z F s A * contrast z F t A) = 0 := by
  let U : Mat := fun j ↦ if j = i then z s else 0
  have hu : vecMul (binaryEmbed s : Fin n → ZMod q) U = z s := by
    funext j
    simp [vecMul, dotProduct, U, ite_apply, mul_ite, binaryEmbed, hs]
  have hv : vecMul (binaryEmbed t : Fin n → ZMod q) U = 0 := by
    funext j
    simp [vecMul, dotProduct, U, ite_apply, mul_ite, binaryEmbed, ht]
  simp only [contrast, sub_mul, Finset.expect_sub_distrib]
  apply sub_eq_zero.mpr
  refine Fintype.expect_equiv (Equiv.addRight U) _ _ fun A ↦ ?_
  simp only [Equiv.coe_addRight, vecMul_add, hu, hv, add_zero]

theorem orthogonal (s t : Bits n) (hne : s ≠ t) :
    (𝔼 A : Mat, contrast z F s A * contrast z F t A) = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  cases hs : s i <;> cases ht : t i <;> simp [hs,ht] at hi
  · simp_rw [mul_comm (contrast z F s _)]
    exact row z F t s i ht hs
  exact row z F s t i hs ht

noncomputable def offsetMean (A : Mat) : ℝ := 𝔼 s, contrast z F s A

theorem energy :
    (𝔼 A : Mat, (offsetMean z F A)^2) =
      (𝔼 s, 𝔼 A : Mat, (contrast z F s A)^2) / (2:ℝ)^n := by
  simp only [offsetMean, sq, Finset.expect_mul, Finset.mul_expect]
  rw [Finset.expect_comm]
  have he (s : Bits n) : (𝔼 A : Mat, 𝔼 t, contrast z F t A * contrast z F s A) =
      (𝔼 A : Mat, contrast z F s A * contrast z F s A) / (2:ℝ)^n := by
    rw [Finset.expect_comm, Fintype.expect_eq_sum_div_card, Finset.sum_eq_single s]
    · simp [Bits]
    · exact fun t _ h ↦ orthogonal z F t s h
    · simp
  simp_rw [he]
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div]
  ring

theorem small (hf : ∀ x, F x ∈ Set.Icc (0:ℝ) 1) :
    (𝔼 A : Mat, (offsetMean z F A)^2) ≤ 1 / (2:ℝ)^n := by
  rw [energy]
  refine div_le_div_of_nonneg_right (Finset.expect_le Finset.univ_nonempty fun s _ ↦
    Finset.expect_le Finset.univ_nonempty fun A _ ↦ ?_) (by positivity)
  unfold contrast
  have h := hf (vecMul (binaryEmbed s : Fin n → ZMod q) A + z s)
  have k := hf (vecMul (binaryEmbed s : Fin n → ZMod q) A)
  nlinarith [h.1, h.2, k.1, k.2]

variable {ι : Type} [Fintype ι] (tag : Masks q n m → ι) (G : ι → (Fin m → ZMod q) → ℝ)

theorem selected (hg : ∀ i x, G i x ∈ Set.Icc (0:ℝ) 1) :
    (𝔼 A : Mat, offsetMean z (G (tag A)) A)^2 ≤ (Fintype.card ι : ℝ) / 2^n := by
  refine (Tangent.mean_square _).trans ?_
  refine (Finset.expect_le_expect (g := fun A ↦ ∑ i, (offsetMean z (G i) A)^2)
    fun A _ ↦ Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ (tag A))).trans ?_
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum fun i _ ↦ small z (G i) (hg i)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end FormalProof4FHE.LWE.GSWOneCircular.Mask
