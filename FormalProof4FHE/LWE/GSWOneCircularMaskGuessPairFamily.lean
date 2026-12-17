import FormalProof4FHE.LWE.GSWOneCircularMaskGuessPair

/-! # Two selected Walsh degrees and the cost of the two-bit perturbation -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Menu.Guess.Spectrum
open Prediction Tangent.Clique Security RecursiveQuadraticParameters
  GSWQuadraticPreimageParameters

variable {r : ℕ → ℕ} (D : ∀ k, ViewObserver k)
  (E : ∀ k, Block.Pool.LayoutAt (r k) (dimension k))
  (u v : ∀ k, Bits (dimension k) → Fin (r k) → ℝ)

noncomputable def paired (k : ℕ) :=
  second (native k) (publicSamples k) (fresh k) (D k) (E k) (u k) (v k)

theorem circular_iff_paired (P : Polynomial ℕ)
    (hv : ∀ k a w, |factor (u k a) w * factor (v k a) w| ≤ ((P.eval k : ℕ) : ℝ))
    (hc : negligible (fun k ↦ ENNReal.ofReal (expense D E k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |paired D E u v k|) := by
  simp_rw [← Direct.origin]
  apply Internal.Shuffle.transfer
  refine negligible_of_le ?_ (negligible_polynomial_mul (decay D E hc) (P * 3))
  intro k
  rw [Polynomial.eval_mul, show Polynomial.eval k (3 : Polynomial ℕ) = 3 by simp,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
  exact ENNReal.ofReal_le_ofReal (second_bound (native k) (publicSamples k)
    (fresh k) (D k) (E k) (u k) (v k) _ (Nat.cast_nonneg _) (hv k))

theorem circular_iff_two (j h : ∀ k, Bits (dimension k) → ℕ)
    (hc : negligible (fun k ↦ ENNReal.ofReal (expense D E k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |paired D E (fun l s _ ↦ (j l s : ℝ)⁻¹)
      (fun l s _ ↦ (h l s : ℝ)⁻¹) k|) := by
  let P : Polynomial ℕ := 2 * (Polynomial.X + 1)^5 + 1
  apply circular_iff_paired D E _ _ (P*P) _ hc
  intro k a w
  rw [abs_mul, Polynomial.eval_mul, Nat.cast_mul]
  have he : P.eval k = dimension k + 1 := by
    simp [P, dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, scale]
  have hd : r k ≤ dimension k := by
    have h := Fintype.card_congr (E k)
    simp only [Fintype.card_sum, Fintype.card_fin] at h
    omega
  rw [he]
  exact mul_le_mul (degree_bound hd w) (degree_bound hd w) (abs_nonneg _) (by positivity)

theorem circular_iff_square (hc : negligible (fun k ↦ ENNReal.ofReal (expense D E k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |paired D E (fun l _ _ ↦ 2 / (r l : ℝ))
      (fun l _ _ ↦ 2 / (r l : ℝ)) k|) := by
  apply circular_iff_paired D E _ _ 1 _ hc
  intro k a w
  rw [abs_mul, Polynomial.eval_one, Nat.cast_one]
  exact (mul_le_of_le_one_right (abs_nonneg _) (center w)).trans (center w)

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Menu.Guess.Spectrum
