import FormalProof4FHE.LWE.GSWOneCircularMaskGuess

/-! # Conditioning the mismatch set without revealing the hidden bits -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Menu.Guess
open Restriction Prediction GSWSampling GSWSelfKey Tangent.Clique Interaction
  Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {r : ℕ → ℕ} (D : ∀ k, ViewObserver k)
  (E : ∀ k, Block.Pool.LayoutAt (r k) (dimension k))
  (A : ∀ k, Bits (dimension k) → Finset (Groups (r k)))

def check (k : ℕ) := trial (native k) (publicSamples k) (D k) (E k)

noncomputable def expense (k : ℕ) := LearningWithErrors.realAdvantage
  (binary (r k) (Security.count k + Security.count k) (narrow k))
  (NoiseFlooding.reduction (fresh k) (check D E k))

noncomputable def remaining (k : ℕ) :=
  change (native k) (publicSamples k) (fresh k) (D k) (E k) (A k)

theorem error_negligible (P : Polynomial ℕ) (ha : ∀ k s, (A k s).Nonempty)
    (hp : ∀ᶠ k in Filter.atTop, (𝔼 s, price (A k s)) ≤ ((P.eval k : ℕ) : ℝ))
    (hc : negligible (fun k ↦ ENNReal.ofReal (expense D E k))) :
    negligible (fun k ↦ ENNReal.ofReal |Direct.curve (native k) (publicSamples k)
      (fresh k) (D k) ∅ - remaining D E A k|) := by
  apply Tangent.Joint.decay
  have hw := double_wide (r := r) (check D E) hc
  refine negligible_of_eventuallyLE ?_ (negligible_polynomial_mul hw (P * 16))
  filter_upwards [hp] with k hk
  rw [Polynomial.eval_mul, show Polynomial.eval k (16 : Polynomial ℕ) = 16 by simp,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    Nat.cast_mul, Nat.cast_ofNat, mul_assoc, sq_abs]
  apply ENNReal.ofReal_le_ofReal
  exact (conditioned (native k) (publicSamples k) (fresh k) (D k) (E k) (A k) (ha k)).trans
    (mul_le_mul_of_nonneg_right hk (mul_nonneg (by norm_num) (advantage_nonneg _ _)))

theorem circular_iff (P : Polynomial ℕ) (ha : ∀ k s, (A k s).Nonempty)
    (hp : ∀ᶠ k in Filter.atTop, (𝔼 s, price (A k s)) ≤ ((P.eval k : ℕ) : ℝ))
    (hc : negligible (fun k ↦ ENNReal.ofReal (expense D E k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |remaining D E A k|) := by
  simp_rw [← Direct.origin]
  exact Internal.Shuffle.transfer _ _ (error_negligible D E A P ha hp hc)

theorem of_bracket (B : ∀ k, Bits (dimension k) → Finset (Groups (r k)))
    (P : Polynomial ℕ) (ha : ∀ k s, (A k s).Nonempty) (hb : ∀ k s, (B k s).Nonempty)
    (hp : ∀ᶠ k in Filter.atTop, (𝔼 s, price (A k s)) ≤ ((P.eval k : ℕ) : ℝ))
    (hq : ∀ᶠ k in Filter.atTop, (𝔼 s, price (B k s)) ≤ ((P.eval k : ℕ) : ℝ))
    (hc : negligible (fun k ↦ ENNReal.ofReal (expense D E k)))
    (hi : negligible (fun k ↦ ENNReal.ofReal (remaining D E A k)))
    (hj : negligible (fun k ↦ ENNReal.ofReal (-remaining D E B k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  simp_rw [← Direct.origin]
  have hu := negligible_ofReal_add hi (error_negligible D E A P ha hp hc)
  have hl := negligible_ofReal_add hj (error_negligible D E B P hb hq hc)
  refine negligible_of_le ?_ (negligible_add hu hl)
  intro k
  let x := Direct.curve (native k) (publicSamples k) (fresh k) (D k) ∅
  rcases le_total 0 x with h | h
  · refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonneg h]
    linarith [le_abs_self (x - remaining D E A k)]
  · refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_of_nonpos h]
    linarith [neg_le_abs (x - remaining D E B k)]

theorem circular_iff_middle
    (hc : negligible (fun k ↦ ENNReal.ofReal (expense D E k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |remaining D E
      (fun j _ ↦ layer (r j) (r j / 2)) k|) := by
  let P : Polynomial ℕ := 2 * (Polynomial.X + 1)^5 + 1
  apply circular_iff D E _ P _ _ hc
  · intro k _
    rw [← Finset.card_pos, Interaction.count]
    exact Nat.choose_pos (Nat.div_le_self _ _)
  · refine Filter.Eventually.of_forall fun k ↦ ?_
    rw [Finset.expect_const Finset.univ_nonempty]
    refine middle_price.trans ?_
    have he : P.eval k = dimension k + 1 := by
      simp [P, dimension, RecursiveFeatureBootstrapParameters.dimension,
        RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, scale]
    have hd : r k ≤ dimension k := by
      have h := Fintype.card_congr (E k)
      simp only [Fintype.card_sum, Fintype.card_fin] at h
      omega
    rw [he, Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.cast_le.mpr hd) _

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Menu.Guess
