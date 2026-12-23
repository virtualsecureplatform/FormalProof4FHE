import FormalProof4FHE.LWE.GSWOneCircularHintTrial

/-! # Conditional fixed-pair Gram search with polynomially many retries -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Blocks
open GSWSampling GSWStoredSecurityView Prediction Reduction WeakCompiler BoundedMoment
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Product
open Equation (Input)

abbrev Search (k m : ℕ) := ℤ → Input k (m+1) → Equation.Certificate (dimension k) (m+1)

variable {r : ℕ → ℕ} (d : ℕ) (H : ∀ k, Search k (r k))

def attempt (k : ℕ) (z : ℤ) : Algorithm k (r k + 1) := fun X ↦
  let C := H k z X
  Gram.output X (Equation.substitute C z)
    (Equation.remainder 0 X C (first k) (second k) (2^IntervalCover.levelAt k))

def test (k : ℕ) (z : ℤ) (X : Input k (r k + 1)) :=
  let C := H k z X
  Gram.Valid (Equation.substitute C z)
    (Equation.remainder 0 X C (first k) (second k) (2^IntervalCover.levelAt k))
    (modulus k) d (narrowPrecision k) (IntervalCover.precision k)

instance (k : ℕ) (z : ℤ) : DecidablePred (test d H k z) := fun X ↦ by
  unfold test Gram.Valid
  infer_instance

theorem sound : Sound (r := r) (attempt H) (test d H) := by
  intro k s X he hp hf
  let C := H k (Fraction.lin s X 0) X
  have ht := Gram.correct s X _ _ (first k) (second k) (2^IntervalCover.levelAt k)
    d _ (IntervalCover.precision k) he
    (Equation.substitute_form 0 s X C (first k) (second k) _) hp
  apply Nat.not_lt_of_ge ht
  simpa only [Pair.fails, attempt, C, Nat.cast_pow, Nat.cast_ofNat] using hf

noncomputable def rowBound (R P : Polynomial ℕ) : Polynomial ℕ :=
  (2 * (2 * (Polynomial.X + 1)^5))^2 * P * R + 1

theorem polynomial_rows (P R : Polynomial ℕ) (k : ℕ) (hr : r k ≤ R.eval k) :
    size r P k ≤ (rowBound R P).eval k := by
  have hd : dimension k = 2 * (k+1)^5 := by
    simp [dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, scale]
  simp only [rowBound, size, trials, hd, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hr) _

theorem circular_of_gram_trials (P : Polynomial ℕ) (D : ∀ k, ViewObserver k)
    (hp : Rare (r := r) (test d H) P)
    (hz : negligible (fun k ↦ ENNReal.ofReal (IntervalCover.zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal (gap (r := size r P) (I := Hint.Index)
      (plans (r := size r P) (fun _ ↦ 0) (solve (r := r) (attempt H) (test d H) P))
        (WeakCompiler.candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (IntervalCover.noise k) (D k))) :=
  circular_of_trials (r := r) (attempt H) (test d H) (sound d H) P D hp hz hc

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Blocks
