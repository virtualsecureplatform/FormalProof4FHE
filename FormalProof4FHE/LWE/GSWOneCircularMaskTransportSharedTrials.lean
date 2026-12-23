import FormalProof4FHE.LWE.GSWOneCircularMaskTransportShared
import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverCertificate

/-! # Independent public trials for a fixed pair with a shared weight ticket -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.WeightTicket
open IntervalCover GSWSampling Prediction Reduction WeakCompiler Security
  RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Mask.Transport.Layer (ticket)

variable {r : ℕ → ℕ} (F : ∀ k, Fraction.Masks k (r k) → Prop)
    (G : ∀ k, Index k → Algorithm k (r k))

def Sound : Prop :=
  ∀ k (s : Fin (dimension k) → Bool) (Y : BatchTranscript (ZMod (modulus k)) (dimension k) (r k)),
    (∀ j, (Carry.error s Y j).natAbs ≤ narrowPrecision k) → F k Y.1 →
    ¬Pair.fails (first k) (second k) (G k (ticket s)) (levelAt k) (precision k) (s,Y)

variable [∀ k, DecidablePred (F k)] (P : Polynomial ℕ)

def copies (k : ℕ) := (2 * dimension k)^2 * P.eval k

abbrev rows (r : ℕ → ℕ) (P : Polynomial ℕ) (k : ℕ) := copies P k * r k

def select (k : ℕ) (w : Index k) : Algorithm k (rows r P k) := fun X ↦
  if h : (Trial.accepted F k (copies P k) X.1).Nonempty then
    let b := (Trial.accepted F k (copies P k) X.1).min' h
    G k w (slice (r := r) k (copies P k) X b)
  else 0

theorem error_le (sound : Sound F G) (k : ℕ) :
    failure (r := rows r P) (select F G P) k ≤
      (Pr[fun A ↦ ¬F k A | $ᵗ Fraction.Masks k (r k)] ^ copies P k).toReal := by
  unfold failure
  rw [← independent]
  apply ENNReal.toReal_mono probEvent_ne_top
  apply probEvent_mono
  intro x hx hf b hb
  let m := copies P k
  let I := Trial.accepted F k m x.2.1
  have hn : I.Nonempty := ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩⟩
  let c := I.min' hn
  let Y := slice (r := r) k m x.2 c
  have hc : F k Y.1 := (Finset.mem_filter.mp (I.min'_mem hn)).2
  have he (j : Fin (r k)) : (Carry.error x.1 Y j).natAbs ≤ narrowPrecision k :=
    Carry.error_bound (rows := rows r P) k x hx (finProdFinEquiv (c,j))
  apply sound k x.1 Y he hc
  have hs : select F G P k (ticket x.1) x.2 = G k (ticket x.1) Y := by
    rw [select, dite_eq_left hn]
  simpa only [fail, Pair.fails, hs] using hf

def Frequent : Prop :=
  ∀ᶠ k : ℕ in Filter.atTop, 1 ≤ ((P.eval k : ℕ) : ℝ) *
    Pr[F k | $ᵗ Fraction.Masks k (r k)].toReal

theorem threshold (sound : Sound F G) (hp : Frequent F P) :
    ∀ᶠ k in Filter.atTop, (dimension k:ℝ)^2 *
      failure (r := rows r P) (select F G P) k ≤ 1/2 := by
  filter_upwards [hp] with k hk
  refine (mul_le_mul_of_nonneg_left (error_le F G P sound k) (sq_nonneg _)).trans ?_
  have h := retry (d := 2 * dimension k) (F k) hk
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow] at h
  unfold copies
  linarith only [h]

theorem circular_of_trials (sound : Sound F G) (hp : Frequent F P) (D : ∀ k, ViewObserver k)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal
      (Hint.gap (r := rows r P) (I := Index) (plans (select F G P)) (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (D k))) :=
  WeightTicket.circular (r := rows r P) (select F G P) D (threshold F G P sound hp) hz hc

end FormalProof4FHE.LWE.GSWOneCircular.WeightTicket
