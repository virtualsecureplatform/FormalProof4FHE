import FormalProof4FHE.LWE.GSWOneCircularMaskGuessSpectrumFamily
import FormalProof4FHE.LWE.GSWOneCircularShuffleSize

/-! # A growing degree cutoff for the signed mismatch spectrum -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Menu.Guess.Spectrum
open Prediction Tangent.Clique Interaction Security RecursiveQuadraticParameters
  GSWQuadraticPreimageParameters

def supportAt {d : ℕ} (w : Bits d) := (guessAt Parity.emptyBits).symm w

noncomputable def low (d : ℕ) (x : ℝ) :=
  Finset.univ.filter fun w : Bits d ↦ ((d:ℝ)+1)^(supportAt w).card * x^2 ≤ 1

theorem low_size (d : ℕ) (x : ℝ) : ((low d x).card : ℝ) * x^2 ≤ 1 := by
  by_cases h : (low d x).Nonempty
  · obtain ⟨w,hw,hm⟩ := Finset.exists_max_image (low d x) (fun v ↦ (supportAt v).card) h
    have hs : low d x ⊆ (Internal.Shuffle.small d (supportAt w).card).image
        (guessAt Parity.emptyBits) := by
      intro v hv
      exact Finset.mem_image.mpr ⟨supportAt v, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hm v hv⟩, Equiv.apply_symm_apply _ _⟩
    have hc := ((Finset.card_le_card hs).trans Finset.card_image_le).trans
      (Internal.Shuffle.small_card d (supportAt w).card)
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg x)) (Finset.mem_filter.mp hw).2
    exact_mod_cast hc
  simp [Finset.not_nonempty_iff_eq_empty.mp h]

variable {r : ℕ → ℕ} (D : ∀ k, ViewObserver k)
  (E : ∀ k, Block.Pool.LayoutAt (r k) (dimension k))

noncomputable def omitted (k : ℕ) := low (r k) (scaleAt D E k)

theorem cutoff (hc : negligible (fun k ↦ ENNReal.ofReal (expense D E k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |remaining D E (fun k _ ↦ omitted D E k) k|) := by
  apply circular_iff D E _ 1 _ hc
  refine Filter.Eventually.of_forall fun k ↦ ?_
  rw [Finset.expect_const Finset.univ_nonempty, Polynomial.eval_one, Nat.cast_one]
  exact low_size _ _

theorem growing (hc : negligible (fun k ↦ ENNReal.ofReal (expense D E k))) (j : ℕ) :
    ∀ᶠ k in Filter.atTop, ∀ w : Bits (r k), (supportAt w).card ≤ j → w ∈ omitted D E k := by
  let P : Polynomial ℕ := (2 * (Polynomial.X + 1)^5 + 1)^j
  have ht := negligible_polynomial_mul (decay D E hc) P
  have hz := ht 0
  simp only [pow_zero, one_mul] at hz
  filter_upwards [hz.eventually (gt_mem_nhds (show (0:ℝ≥0∞) < 1 by norm_num))] with k hk
  have he : P.eval k = (dimension k + 1)^j := by
    simp [P, dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, scale]
  have hd : r k ≤ dimension k := by
    have h := Fintype.card_congr (E k)
    simp only [Fintype.card_sum, Fintype.card_fin] at h
    omega
  have hx : (0:ℝ) ≤ scaleAt D E k := Real.sqrt_nonneg _
  change ((P.eval k : ℕ) : ℝ≥0∞) * ENNReal.ofReal (scaleAt D E k) < 1 at hk
  rw [he, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    Nat.cast_pow, Nat.cast_add, Nat.cast_one, ← ENNReal.ofReal_one,
    ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at hk
  have hb : (1:ℝ) ≤ ((dimension k:ℝ)+1)^j := one_le_pow₀ (by simp)
  have hu := (le_mul_of_one_le_left hx hb).trans hk.le
  intro w hw
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans ?_ hk.le⟩
  exact mul_le_mul ((pow_le_pow_left₀ (by positivity)
    (add_le_add_left (Nat.cast_le.mpr hd) 1) _).trans
      (pow_le_pow_right₀ (by simp) hw)) (pow_le_of_le_one hx hu (by decide)) (sq_nonneg _) (by positivity)

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Menu.Guess.Spectrum
