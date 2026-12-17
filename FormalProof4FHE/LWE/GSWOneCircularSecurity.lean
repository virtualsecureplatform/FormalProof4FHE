import FormalProof4FHE.LWE.GSWOneCircularPair

/-! # Asymptotic security conditional on a single public approximation algorithm

Both LWE hypotheses concern the explicit adversaries produced by the
reduction. The remaining approximation premise is a probability bound
on one fixed pair, without access to any of the fresh output rows. -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Security
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters GSWSampling Reduction

def first (k : ℕ) : Fin (dimension k) := ⟨0, by have := dimension_ge k; omega⟩
def second (k : ℕ) : Fin (dimension k) := ⟨1, dimension_ge k⟩

theorem distinct (k : ℕ) : first k ≠ second k := by
  intro h
  have : 0 = 1 := congrArg Fin.val h
  omega

abbrev ViewObserver (k : ℕ) := Observer (native k) (dimension k) (publicSamples k)
abbrev Algorithm (k r : ℕ) := Pair.Solver (modulus k) (dimension k) r
abbrev count (k : ℕ) := errorCount (native k) (dimension k) (publicSamples k)

variable {r : ℕ → ℕ} (S : ∀ k, Algorithm k (r k)) (D : ∀ k, ViewObserver k)

noncomputable def pairError (k : ℕ) : ℝ≥0∞ :=
  Pr[Pair.fails (first k) (second k) (S k) (cutoff k) (tolerance k) |
    Pair.instanceDraw (dimension k) (r k) (narrow k)]

def builder (k : ℕ) := Pair.expand (first k) (second k) (S k)

noncomputable def jointError (k : ℕ) : ℝ≥0∞ :=
  Pr[Product.miss (native k) (publicSamples k) (cutoff k) (builder S k) (tolerance k) |
    tapes (narrow k) (dimension k) (r k) (count k)]

theorem joint_negligible (h : negligible (pairError S)) :
    negligible (jointError S) := by
  let P : Polynomial ℕ := (2 * (Polynomial.X + 1) ^ 5) ^ 2
  refine negligible_of_le ?_ (negligible_polynomial_mul h P)
  intro k
  refine (Pair.joint_le (first k) (second k) (S k) (distinct k) (native k)
    (publicSamples k) (cutoff k) (tolerance k) (narrow k)).trans ?_
  have he : P.eval k = dimension k * dimension k := by
    simp [P, dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, scale, pow_two]
  rw [he]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.sub_le _ _))) (by positivity)

def realReduction (k : ℕ) :=
  reduce (Product.compiler (native k) (publicSamples k) (cutoff k) (builder S k))
    (wideRadius k) (retries k)
    (liftObserver (native k) (dimension k) (publicSamples k) (D k))

def zeroReduction (k : ℕ) :=
  NoiseFlooding.reduction (fresh k)
    (liftObserver (native k) (dimension k) (publicSamples k) (D k))

noncomputable def realCost (k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (dimension k) (r k + count k) (narrow k))
    (realReduction S D k)

noncomputable def zeroCost (k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (dimension k) (count k) (narrow k))
    (zeroReduction D k)

theorem circular_of_pair (hpair : negligible (pairError S))
    (hreal : negligible (fun k ↦ ENNReal.ofReal (realCost S D k)))
    (hzero : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k))) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) := by
  have hj : negligible (fun k ↦ ENNReal.ofReal (jointError S k).toReal) :=
    negligible_of_le (fun _ ↦ ENNReal.ofReal_toReal_le) (joint_negligible S hpair)
  have bound := negligible_ofReal_add
    (negligible_ofReal_add (negligible_ofReal_add native_overhead_negligible hj) hreal)
    (negligible_ofReal_add hzero native_overhead_negligible)
  refine negligible_of_eventuallyLE ?_ bound
  filter_upwards [Filter.eventually_ge_atTop 3] with k hk
  exact ENNReal.ofReal_le_ofReal (family_le k hk (native k) rfl rfl (builder S k) (D k))

end FormalProof4FHE.LWE.GSWOneCircular.Security
