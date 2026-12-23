import FormalProof4FHE.LWE.GSWOneCircularCornerBound

/-! # Restoring a prescribed list at the native parameters -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Corner
open GSWSampling Security Restriction RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {d l : ℕ → ℕ} (e : ∀ k, Fin (d k) ⊕ Fin (l k) ≃ Fin (dimension k))
  (D : ∀ k, ViewObserver k) (I : ∀ k, List (Triangle.Index (d k)))

def listTrial (k : ℕ) := restoreTest (e k) (native k) (publicSamples k) (D k) (I k)

noncomputable def listCost (k : ℕ) := LearningWithErrors.realAdvantage
  (binary (d k) (count k) (narrow k))
  (NoiseFlooding.reduction (fresh k) (listTrial e D I k))

noncomputable def listGap (k : ℕ) :=
  gap (keep _ (I k)) (e k) (native k) (publicSamples k) (fresh k) (D k)

variable (hn : ∀ k, (I k).Nodup) (P : Polynomial ℕ)
  (hp : ∀ᶠ k in Filter.atTop, 2^(I k).length ≤ P.eval k)

include hn hp in
theorem list_difference
    (hb : negligible (fun k ↦ ENNReal.ofReal (listCost e D I k)))
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k))) :
    negligible (fun k ↦ ENNReal.ofReal |fullGap D k - listGap e D I k|) := by
  have h₁ := wide_negligible (r := d) (listTrial e D I) hb
  have h₂ := wide_negligible (r := dimension)
    (fun k ↦ liftObserver (native k) (dimension k) (publicSamples k) (D k)) hz
  have h₃ : negligible (fun k ↦ ENNReal.ofReal
      (2^(I k).length * LearningWithErrors.realAdvantage (binary (d k) (count k) (fresh k))
        (listTrial e D I k))) := by
    refine negligible_of_eventuallyLE ?_ (negligible_polynomial_mul h₁ P)
    filter_upwards [hp] with k hk
    rw [ENNReal.ofReal_mul (by positivity), ← Nat.cast_ofNat (n := 2) (R := ℝ),
      ← Nat.cast_pow, ENNReal.ofReal_natCast]
    exact mul_le_mul_left (Nat.cast_le.mpr hk) _
  refine negligible_of_le ?_ (negligible_ofReal_add h₃ h₂)
  intro k
  exact ENNReal.ofReal_le_ofReal (restore_bound (e k) (native k) (publicSamples k)
    (fresh k) (D k) (I k) (hn k))

include hn hp in
theorem circular_iff_list
    (hb : negligible (fun k ↦ ENNReal.ofReal (listCost e D I k)))
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (listGap e D I k)) := by
  have h := list_difference e D I hn P hp hb hz
  change negligible (fun k ↦ ENNReal.ofReal (fullGap D k)) ↔ _
  constructor
  · intro hf
    refine negligible_of_le ?_ (negligible_ofReal_add hf h)
    intro k
    exact ENNReal.ofReal_le_ofReal (by linarith [neg_le_abs (fullGap D k - listGap e D I k)])
  · intro hg
    refine negligible_of_le ?_ (negligible_ofReal_add hg h)
    intro k
    exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (fullGap D k - listGap e D I k)])

end FormalProof4FHE.LWE.GSWOneCircular.Corner
