import FormalProof4FHE.LWE.GSWOneCircularDirectPool

/-! # Central layers and the remaining initial segment of the fresh stored-key game -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Square
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable (D : ∀ k, ViewObserver k)

def observer (k : ℕ) := pooled (native k) (publicSamples k) (D k) (sourceDimension k)

noncomputable def cost (k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (sourceDimension k) (count k + count k) (narrow k))
    (NoiseFlooding.reduction (fresh k) (observer D k))

noncomputable def allowance (k : ℕ) :=
  budget (fresh k) (native k) (publicSamples k) (D k) (sourceDimension k)

theorem decay (hc : negligible (fun k ↦ ENNReal.ofReal (cost D k))) :
    negligible (fun k ↦ ENNReal.ofReal (allowance D k)) := by
  have ht : negligible (fun k ↦ ENNReal.ofReal (overhead (count k + count k) k)) := by
    simpa only [Polynomial.eval_add, rowPolynomial_eval] using
      overhead_negligible (rowPolynomial + rowPolynomial)
  have hw : negligible (fun k ↦ ENNReal.ofReal (LearningWithErrors.realAdvantage
      (binary (sourceDimension k) (count k + count k) (fresh k)) (observer D k))) := by
    refine negligible_of_le ?_ (negligible_ofReal_add hc ht)
    intro k
    apply ENNReal.ofReal_le_ofReal
    refine (zero_narrow (sourceDimension k) (narrow k) (wideRadius k) (retries k)
      (narrow_support_bound k) (observer D k)).trans (add_le_add le_rfl ?_)
    unfold overhead Reduction.loss
    gcongr
    exact Nat.le_add_right _ _
  let P : Polynomial ℕ := 32 * (2 * (Polynomial.X + 1)^5 + 1)^2
  refine negligible_of_le ?_ (negligible_polynomial_mul hw P)
  intro k
  have he : P.eval k = 32 * (dimension k + 1)^2 := by
    simp [P, dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, scale]
  rw [he, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  exact le_rfl

def start (k : ℕ) := (sourceDimension k + 1) / 2

theorem central_decay (hc : negligible (fun k ↦ ENNReal.ofReal (cost D k)))
    (j : ℕ → ℕ) (lo : ∀ᶠ k in Filter.atTop, start k ≤ j k)
    (hi : ∀ᶠ k in Filter.atTop, j k + start k ≤ dimension k) :
    negligible (fun k ↦ ENNReal.ofReal (Interaction.mean
      (energy (fresh k) (native k) (publicSamples k) (D k)) (j k))) := by
  refine negligible_of_eventuallyLE ?_ (decay D hc)
  filter_upwards [lo, hi] with k hl hh
  unfold start at hl hh
  exact ENNReal.ofReal_le_ofReal (all_layers _ _ _ _ (sourceDimension k) (j k)
    (by omega) (by omega))

noncomputable def increment (k j : ℕ) :=
  Interaction.mean (response D k) j - Interaction.mean (response D k) (j+1)

noncomputable def initial (k : ℕ) := ∑ j ∈ Finset.range (start k), increment D k j

theorem initial_eq (k : ℕ) :
    initial D k = response D k ∅ - Interaction.mean (response D k) (start k) := by
  unfold initial increment
  rw [Finset.sum_range_sub']
  simp [Interaction.mean, Interaction.layer]

theorem circular_iff_initial (hc : negligible (fun k ↦ ENNReal.ofReal (cost D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |initial D k|) := by
  simp_rw [← origin]
  apply Internal.Shuffle.transfer
  refine SearchFiber.decay_of_square _ (fun _ ↦ abs_nonneg _) ?_
  refine negligible_of_le ?_ (decay D hc)
  intro k
  have hd : 2 * sourceDimension k ≤ dimension k := by
    rw [← Interaction.size k]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos (scale_pos k) _))
  have hp : 0 < sourceDimension k := pow_pos (scale_pos k) _
  rw [initial_eq, response, sub_sub_cancel, sq_abs]
  unfold start
  exact ENNReal.ofReal_le_ofReal (curve_sq _ _ _ _ (sourceDimension k) _
    (by omega) (by omega))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Square
