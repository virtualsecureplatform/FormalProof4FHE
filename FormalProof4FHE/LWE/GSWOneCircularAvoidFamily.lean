import FormalProof4FHE.LWE.GSWOneCircularAvoidBound

/-! # A binary LWE reduction for observers with path-dependent hidden blocks -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Avoid
open GSWSampling Restriction Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open GSWStoredSecurityView

variable {d l h N : ℕ → ℕ} [∀ k, NeZero (N k)] {C : ℕ → Type} [∀ k, Fintype (C k)]
  (E : ∀ k, Fin (N k) → Fin (d k) ⊕ Fin (l k) ≃ Fin (dimension k))
  (coins : ∀ k, ProbComp (C k))
  (T : ∀ k, Challenge (native k) (dimension k) (publicSamples k) → C k →
    Sketch.Tree (Fin (count k)) (ZMod (modulus k)) (h k))

def observer (k : ℕ) : ViewObserver k :=
  view (native k) (publicSamples k) (coins k) (T k)

def trial (k : ℕ) := test (native k) (publicSamples k) (E k) (coins k) (T k)

noncomputable def cost (k : ℕ) := LearningWithErrors.realAdvantage
  (binary (d k) (count k) (narrow k))
  (NoiseFlooding.reduction (fresh k) (trial E coins T k))

theorem circular_of_sparse (P : Polynomial ℕ)
    (hn : ∀ᶠ k in Filter.atTop, N k ≤ P.eval k)
    (hs : ∀ᶠ k in Filter.atTop, Sparse (native k) (publicSamples k) (E k) (T k))
    (hb : negligible (fun k ↦ ENNReal.ofReal (cost E coins T k)))
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost (observer coins T) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (observer coins T k))) := by
  have h₁ := wide_negligible (r := d) (trial E coins T) hb
  have h₂ := wide_negligible (r := dimension)
    (fun k ↦ liftObserver (native k) (dimension k) (publicSamples k) (observer coins T k)) hz
  refine negligible_of_eventuallyLE ?_ (negligible_add (negligible_polynomial_mul h₁ P) h₂)
  filter_upwards [hs, hn] with k hk hp
  refine (ENNReal.ofReal_le_ofReal (sparse_bound (native k) (publicSamples k)
    (E k) (coins k) (T k) (fresh k) hk)).trans ?_
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl)
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp) (by positivity)

end FormalProof4FHE.LWE.GSWOneCircular.Avoid
