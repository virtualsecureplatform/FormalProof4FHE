import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverBlocks

/-! # Compiling from one publicly checkable certificate among polynomially many trials -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalCover
open GSWSampling GSWStoredSecurityView Prediction Reduction WeakCompiler BoundedMoment

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity (Candidate)

variable {r : ℕ → ℕ} (H : ∀ k, Fraction.Masks k (r k) → Fraction.Certificate (dimension k) (r k))

def passes (k : ℕ) (A : Fraction.Masks k (r k)) :=
  Fraction.Pass (A,0) (H k A) (first k) (second k) (2^levelAt k) (narrowPrecision k) (precision k)

instance (k : ℕ) : DecidablePred (passes H k) := fun A ↦ by
  unfold passes Fraction.Pass
  infer_instance

noncomputable def passRate (k : ℕ) :=
  Pr[passes H k | $ᵗ Fraction.Masks k (r k)].toReal

def trials (P : Polynomial ℕ) (k : ℕ) := dimension k ^ 2 * P.eval k

def slice (k m : ℕ) (X : BatchTranscript (ZMod (modulus k)) (dimension k) (m * r k))
    (b : Fin m) : BatchTranscript (ZMod (modulus k)) (dimension k) (r k) :=
  (blocks k (r k) m X.1 b, fun j ↦ X.2 (finProdFinEquiv (b,j)))

namespace Trial

variable (F : ∀ k, Fraction.Masks k (r k) → Prop) [∀ k, DecidablePred (F k)]
  (G : ∀ k, Algorithm k (r k))

def accepted (k m : ℕ) (A : Fraction.Masks k (m*r k)) :=
  Finset.univ.filter fun b ↦ F k (blocks k (r k) m A b)

def solve (P : Polynomial ℕ) (k : ℕ) : Algorithm k (trials P k * r k) := fun X ↦
  if h : (accepted F k (trials P k) X.1).Nonempty then
    let b := (accepted F k (trials P k) X.1).min' h
    let Y := slice (r := r) k (trials P k) X b
    G k Y
  else 0

theorem error_le (sound : ∀ k (s : Fin (dimension k) → Bool)
    (Y : BatchTranscript (ZMod (modulus k)) (dimension k) (r k)),
    (∀ j, (Carry.error s Y j).natAbs ≤ narrowPrecision k) → F k Y.1 →
    ¬Pair.fails (first k) (second k) (G k) (levelAt k) (precision k) (s,Y))
    (P : Polynomial ℕ) (k : ℕ) :
    error (r := fun k ↦ trials P k * r k) (solve F G P) k ≤
      Pr[fun A ↦ ¬F k A | $ᵗ Fraction.Masks k (r k)] ^ trials P k := by
  unfold error
  rw [← independent]
  apply probEvent_mono
  intro x hx hf b hb
  let m := trials P k
  let I := accepted F k m x.2.1
  have hn : I.Nonempty := ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩⟩
  let c := I.min' hn
  let Y := slice (r := r) k m x.2 c
  have hc : F k Y.1 := (Finset.mem_filter.mp (I.min'_mem hn)).2
  have he (j : Fin (r k)) : (Carry.error x.1 Y j).natAbs ≤ narrowPrecision k :=
    Carry.error_bound (rows := fun u ↦ trials P u * r u) k x hx (finProdFinEquiv (c,j))
  have hs : solve F G P k x.2 = G k Y := by
    rw [solve, dite_eq_left hn]
  apply sound k x.1 Y he hc
  simpa only [Pair.fails, hs] using hf

end Trial

def accepted (k m : ℕ) (A : Fraction.Masks k (m*r k)) :=
  Finset.univ.filter fun b ↦ passes H k (blocks k (r k) m A b)

def solve (P : Polynomial ℕ) (k : ℕ) : Algorithm k (trials P k * r k) := fun X ↦
  Trial.solve (r := r) (passes H) (Fraction.solve H) P k X

theorem error_le (P : Polynomial ℕ) (k : ℕ) :
    error (r := fun k ↦ trials P k * r k) (solve H P) k ≤
      Pr[fun A ↦ ¬passes H k A | $ᵗ Fraction.Masks k (r k)] ^ trials P k := by
  apply Trial.error_le (r := r) (passes H) (Fraction.solve H)
  intro i s Y he hc hf
  have ht := Fraction.correct s Y (H i Y.1) (first i) (second i) (2^levelAt i)
    _ (precision i) he hc
  apply Nat.not_lt_of_ge ht
  simpa only [Pair.fails, Fraction.solve, Nat.cast_pow, Nat.cast_ofNat] using hf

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
      (plan (r := fun u ↦ trials P u * r u) (solve H P)) (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (D k))) :=
  circular_of_pair (r := fun k ↦ trials P k * r k) (solve H P) D (pair_threshold H P hp) hz hc

end FormalProof4FHE.LWE.GSWOneCircular.IntervalCover
