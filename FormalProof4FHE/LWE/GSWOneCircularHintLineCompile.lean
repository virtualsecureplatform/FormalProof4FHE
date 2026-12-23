import FormalProof4FHE.LWE.GSWOneCircularHintLineObjective
import FormalProof4FHE.LWE.GSWOneCircularHintLineFixed

/-! # Compiling an effective matrix and product digits into the full fresh-key test -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Line.Rank.Project
open GSWSampling GSWStoredSecurityView Prediction Reduction WeakCompiler BoundedMoment
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Product
open Blocks Retry

abbrev Proposal (k m : ℕ) :=
  Fraction.Masks k (m+1) → Mixed.Normal.Data (dimension k) (m+1)

variable {r : ℕ → ℕ} (f : ∀ k, ZMod (modulus k) → ℤ)
  (H : ∀ k, Proposal k (r k)) (K : ℕ → ℕ) (P : Polynomial ℕ)

def search (k : ℕ) : MaskSearch k (r k) := fun A ↦
  let X : Rank.Input k (r k+1) := (A,0)
  let a := left (f k) X
  (witness X (H k A) (first k) (second k) (2^IntervalCover.levelAt k) a (K k),
    right (H k A) a (K k) (modulus k))

def budget (r K : ℕ → ℕ) (k : ℕ) := (r k+1) * (K k * narrowPrecision k)

def passesAtScore (k : ℕ) (a : VecAt k) (B : Fraction.Masks k (r k)) :=
  let A := prepend a B
  objective (A,0) (H k A) (first k) (second k) (2^IntervalCover.levelAt k)
    (f k ∘ a) (K k) (narrowPrecision k) ≤ modulus k * (IntervalCover.precision k / 2)

theorem criterion (k : ℕ) (a : VecAt k) :
    fixed f (search f H K) (budget r K) k a = passesAtScore f H K k a := by
  funext B
  apply propext
  let A := prepend a B
  let D := H k A
  have ha : left (f k) (A,0) = f k ∘ a := by
    funext i
    simp [left,A,prepend]
  have h := built (A,0) D (first k) (second k) (2^IntervalCover.levelAt k)
    (left (f k) (A,0)) (K k) (narrowPrecision k) (IntervalCover.precision k / 2)
  rw [ha] at h
  simp only [fixed,Retry.check,readMasks,search,passesAtScore]
  unfold A at ha
  rw [ha]
  exact (and_iff_right (drift_cost D (f k ∘ a) (K k) (modulus k)
    (narrowPrecision k))).trans h

def poorScore (k : ℕ) (a : VecAt k) :=
  ((P.eval k:ℕ):ℝ) * Pr[passesAtScore f H K k a | $ᵗ Fraction.Masks k (r k)].toReal < 1

theorem circular_of_score (R S : Polynomial ℕ) (D : ∀ k, ViewObserver k)
    (hr : ∀ᶠ k in Filter.atTop, r k ≤ R.eval k)
    (hs : ∀ᶠ k in Filter.atTop, K k ≤ S.eval k)
    (hp : ∀ᶠ k in Filter.atTop, (dimension k : ℝ)^2 *
      Pr[poorScore f H K P k | $ᵗ VecAt k].toReal ≤ 1/2)
    (hz : negligible (fun k ↦ ENNReal.ofReal (IntervalCover.zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal
      (Hint.gap (r := size r P) (I := Grid (budget r K))
        (Line.family (baseAt f (readMasks (search f H K)) (budget r K) P)
          (slopeAt f (readMasks (search f H K)) (budget r K) P) (budget r K))
        (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (IntervalCover.noise k) (D k))) := by
  apply circular_of_fixed f (search f H K) (budget r K) P
    ((R+1)*(S*(Polynomial.X+1)^4)) D _ _ hz hc
  · filter_upwards [hr,hs] with k h h'
    simp only [budget,narrowPrecision,scale,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X]
    gcongr
  · filter_upwards [hp] with k h
    have he : scarce f (search f H K) (budget r K) P k = poorScore f H K P k := by
      funext a
      rw [scarce,poorScore,criterion]
    rwa [he]

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Line.Rank.Project
