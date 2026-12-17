import FormalProof4FHE.LWE.GSWOneCircularSearchSpectrum

/-! # Removing any polynomial set of conditional coefficients with one binary LWE test -/

open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.SearchSpectrum
open Prediction High Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

abbrev Input (k d : ℕ) := BatchTranscript (ZMod (modulus k)) d (d.choose 2)

variable {d h : ℕ → ℕ}
  (S : ∀ k, Input k (d k) → ProbComp (Bits (d k)))
  (T : ∀ k, Bits (d k) × Input k (d k) → Finset (Bits (d k)))

noncomputable def cost (k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (d k) ((d k).choose 2 + 1) (narrow k))
    (RandomCheck.test (blind (cutoff k) (S k)) (narrowPrecision k))

theorem blind_negligible (hb : negligible (fun k ↦ ENNReal.ofReal (cost S k))) :
    negligible (fun k ↦ ENNReal.ofReal
      (RandomCheck.score (blind (cutoff k) (S k)) (narrow k))) := by
  refine negligible_of_le ?_ (negligible_add Validation.accidental_negligible hb)
  intro k
  refine (RandomCheck.bound _ (narrowPrecision k) (narrow k) (narrow_support_bound k)).trans ?_
  apply add_le_add _ le_rfl
  unfold Validation.accidental
  exact le_mul_of_one_le_left' (le_add_self)

theorem mass_negligible (hb : negligible (fun k ↦ ENNReal.ofReal (cost S k)))
    (P : Polynomial ℕ) (hc : ∀ k x, (T k x).card ≤ P.eval k) :
    negligible (fun k ↦ ENNReal.ofReal (mass (cutoff k) (narrow k) (S k) (T k))) := by
  refine negligible_of_le ?_ (negligible_polynomial_mul (blind_negligible S hb) P)
  intro k
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (mass_le _ _ _ _ _ (hc k))

variable (e : ∀ k, Fin (d k) ⊕ Fin (dimension k - d k) ≃ Fin (dimension k))
  (D : ∀ k, ViewObserver k) (hh : ∀ k, h k ≤ d k)

def family (h : ℕ → ℕ) (p k : ℕ) :=
  Query.solver (cutoff k) (High.observer e D k) (h k) (digits k) (Query.depth p k)

theorem circular_of_tail
    (lo : ∀ᶠ k in Filter.atTop, Core.width k ≤ d k) (hi : ∀ k, d k ≤ dimension k)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hb : negligible (fun k ↦ ENNReal.ofReal (suffixCost e D hh k)))
    (hv : ∀ p, negligible (fun k ↦ ENNReal.ofReal (cost (family e D h p) k)))
    (U : ℕ → ∀ k, Bits (d k) × Input k (d k) → Finset (Bits (d k)))
    (P : ℕ → Polynomial ℕ) (hc : ∀ p k x, (U p k x).card ≤ (P p).eval k)
    (hr : ∀ p, negligible (fun k ↦ ENNReal.ofReal
      |tail (cutoff k) (narrow k) (family e D h p k) (U p k)|)) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  apply Query.circular_of_search e D hh lo hi hz hb
  intro p
  have hm := mass_negligible (family e D h p) (U p) (hv p) (P p) (hc p)
  refine negligible_of_le ?_ (negligible_ofReal_add hm (hr p))
  intro k
  apply ENNReal.ofReal_le_ofReal
  exact sub_le_iff_le_add.mp ((le_abs_self _).trans
    (residual (cutoff k) (narrow k) (family e D h p k) (U p k))) |>.trans
      (add_le_add le_rfl (le_abs_self _))

end FormalProof4FHE.LWE.GSWOneCircular.SearchSpectrum
