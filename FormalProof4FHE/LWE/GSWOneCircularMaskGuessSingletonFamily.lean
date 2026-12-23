import FormalProof4FHE.LWE.GSWOneCircularMaskGuessSingleton

/-! # Discarding any chosen positive Walsh degree in the remaining signed sum -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Menu.Guess.Spectrum
open Prediction Tangent.Clique Security RecursiveQuadraticParameters
  GSWQuadraticPreimageParameters

variable {r : ℕ → ℕ} (D : ∀ k, ViewObserver k)
  (E : ∀ k, Block.Pool.LayoutAt (r k) (dimension k))
  (v : ∀ k, Bits (dimension k) → Fin (r k) → ℝ)

noncomputable def adjusted (k : ℕ) :=
  weighted (native k) (publicSamples k) (fresh k) (D k) (E k) (v k)

theorem circular_iff_adjusted (P : Polynomial ℕ)
    (hv : ∀ k a w, |factor (v k a) w| ≤ ((P.eval k : ℕ) : ℝ))
    (hc : negligible (fun k ↦ ENNReal.ofReal (expense D E k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |adjusted D E v k|) := by
  simp_rw [← Direct.origin]
  apply Internal.Shuffle.transfer
  refine negligible_of_le ?_ (negligible_polynomial_mul (decay D E hc) (P * 3))
  intro k
  rw [Polynomial.eval_mul, show Polynomial.eval k (3 : Polynomial ℕ) = 3 by simp,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
  exact ENNReal.ofReal_le_ofReal (weighted_bound (native k) (publicSamples k)
    (fresh k) (D k) (E k) (v k) _ (Nat.cast_nonneg _) (hv k))

theorem degree_bound {d m j : ℕ} (hd : d ≤ m) (w : Bits d) :
    |factor (fun _ ↦ (j:ℝ)⁻¹) w| ≤ ((m + 1 : ℕ) : ℝ) := by
  have hw : (supportAt w).card ≤ m :=
    le_trans (by simpa using Finset.card_le_univ (supportAt w)) hd
  have hj : (j : ℝ)⁻¹ ≤ 1 := by
    by_cases h : j = 0
    · simp [h]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
  rw [degree_factor, Nat.cast_add, Nat.cast_one]
  refine (abs_sub _ _).trans ?_
  rw [abs_one, abs_of_nonneg (by positivity : 0 ≤ ((supportAt w).card : ℝ) * (j : ℝ)⁻¹),
    add_comm]
  exact add_le_add_left ((mul_le_of_le_one_right (by positivity) hj).trans
    (Nat.cast_le.mpr hw)) _

theorem circular_iff_degree (j : ∀ k, Bits (dimension k) → ℕ)
    (hc : negligible (fun k ↦ ENNReal.ofReal (expense D E k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |adjusted D E (fun l s _ ↦ (j l s : ℝ)⁻¹) k|) := by
  let P : Polynomial ℕ := 2 * (Polynomial.X + 1)^5 + 1
  apply circular_iff_adjusted D E _ P _ hc
  intro k a w
  have he : P.eval k = dimension k + 1 := by
    simp [P, dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, scale]
  have hd : r k ≤ dimension k := by
    have h := Fintype.card_congr (E k)
    simp only [Fintype.card_sum, Fintype.card_fin] at h
    omega
  rw [he]
  exact degree_bound hd w

theorem circular_iff_center (hc : negligible (fun k ↦ ENNReal.ofReal (expense D E k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |adjusted D E (fun l _ _ ↦ 2 / (r l : ℝ)) k|) := by
  apply circular_iff_adjusted D E _ 1 _ hc
  intro k a w
  simpa using center w

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Menu.Guess.Spectrum
