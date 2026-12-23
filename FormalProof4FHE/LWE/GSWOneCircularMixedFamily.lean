import FormalProof4FHE.LWE.GSWOneCircularMixed
import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverCertificate

/-! # Mixed public certificates for the full stored-key game -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Mixed
open IntervalCover GSWSampling GSWStoredSecurityView Prediction Reduction WeakCompiler BoundedMoment

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity (Candidate)

variable {r : ℕ → ℕ} (H : ∀ k, Fraction.Masks k (r k) → Witness (dimension k) (r k))

def passes (k : ℕ) (A : Fraction.Masks k (r k)) :=
  Valid (A,0) (H k A) (first k) (second k) (2^levelAt k) (narrowPrecision k) (precision k)

instance (k : ℕ) : DecidablePred (passes H k) := fun A ↦ by
  unfold passes Valid
  infer_instance

noncomputable def passRate (k : ℕ) :=
  Pr[passes H k | $ᵗ Fraction.Masks k (r k)].toReal

def single (k : ℕ) : Algorithm k (r k) := fun X ↦ output X (H k X.1)

def solve (P : Polynomial ℕ) (k : ℕ) : Algorithm k (trials P k * r k) := fun X ↦
  Trial.solve (r := r) (passes H) (single H) P k X

theorem error_le (P : Polynomial ℕ) (k : ℕ) :
    error (r := fun k ↦ trials P k * r k) (solve H P) k ≤
      Pr[fun A ↦ ¬passes H k A | $ᵗ Fraction.Masks k (r k)] ^ trials P k := by
  apply Trial.error_le (r := r) (passes H) (single H)
  intro i s Y he hc hf
  have ht := Mixed.correct s Y (H i Y.1) (first i) (second i) (2^levelAt i)
    _ (precision i) he hc
  apply Nat.not_lt_of_ge ht
  simpa only [Pair.fails, single, Nat.cast_pow, Nat.cast_ofNat] using hf

theorem pair_threshold (P : Polynomial ℕ)
    (hp : ∀ᶠ k : ℕ in Filter.atTop, 1 ≤ ((P.eval k:ℕ):ℝ) * passRate H k) :
    ∀ᶠ k in Filter.atTop, (dimension k:ℝ)^2 *
      (error (r := fun k ↦ trials P k * r k) (solve H P) k).toReal ≤ 2 := by
  filter_upwards [hp] with k hk
  refine le_trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono
    (ENNReal.pow_ne_top probEvent_ne_top) (error_le H P k)) (sq_nonneg _)) ?_
  exact (retry (passes H k) hk).trans (by norm_num)

theorem circular_of_certificates (P : Polynomial ℕ) (D : ∀ k, ViewObserver k)
    (hp : ∀ᶠ k : ℕ in Filter.atTop, 1 ≤ ((P.eval k:ℕ):ℝ) * passRate H k)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal (binaryGap
      (IntervalCover.plan (r := fun u ↦ trials P u * r u) (solve H P)) (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (D k))) :=
  IntervalCover.circular_of_pair (r := fun k ↦ trials P k * r k) (solve H P) D (pair_threshold H P hp) hz hc

end FormalProof4FHE.LWE.GSWOneCircular.Mixed
