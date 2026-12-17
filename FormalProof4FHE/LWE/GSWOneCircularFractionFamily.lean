import FormalProof4FHE.LWE.GSWOneCircularFractionBound

/-! # From a search on uniform masks to the joint fresh GSW game -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Fraction
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

abbrev Masks (k r : ℕ) := Matrix (Fin (dimension k)) (Fin r) (ZMod (modulus k))

theorem masks_uniform (k r : ℕ) :
    evalDist ((fun x ↦ x.2.1) <$> Pair.instanceDraw (dimension k) r (narrow k)) =
      evalDist ($ᵗ Masks k r) := by
  simp only [Pair.instanceDraw, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  rw [SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp)]
  conv_rhs => rw [← bind_pure ($ᵗ Masks k r)]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  exact SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp) _

variable {rows : ℕ → ℕ} (search : ∀ k, Masks k (rows k) → Certificate (dimension k) (rows k))

def solve (k : ℕ) : Algorithm k (rows k) := fun X ↦ correction X (search k X.1)

def rejected (k : ℕ) (A : Masks k (rows k)) :=
  ¬Pass (A, 0) (search k A) (first k) (second k) (weight k) (narrowPrecision k) (tolerance k)

noncomputable def rejection (k : ℕ) : ℝ≥0∞ :=
  Pr[rejected search k | $ᵗ Masks k (rows k)]

theorem pair_le (k : ℕ) : pairError (solve search) k ≤ rejection search k := by
  have h := probEvent_congr' (p := rejected search k) (q := rejected search k)
    (fun _ _ ↦ Iff.rfl) (masks_uniform k (rows k))
  rw [probEvent_map] at h
  refine le_trans ?_ h.le
  apply probEvent_mono
  intro x hx hf hp
  apply Nat.not_lt_of_ge (correct x.1 x.2 (search k x.2.1) (first k) (second k)
    (weight k) _ (tolerance k) (Carry.error_bound k x hx) hp)
  simpa only [solve, Pair.fails, weight, Nat.cast_pow, Nat.cast_ofNat, cutoff] using hf

theorem circular_of_search (hs : negligible (rejection search)) (D : ∀ k, ViewObserver k)
    (hreal : negligible (fun k ↦ ENNReal.ofReal (realCost (solve search) D k)))
    (hzero : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k))) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) :=
  circular_of_pair (solve search) D (negligible_of_le (pair_le search) hs) hreal hzero

end FormalProof4FHE.LWE.GSWOneCircular.Fraction
