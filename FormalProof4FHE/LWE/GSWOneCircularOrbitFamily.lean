import FormalProof4FHE.LWE.GSWOneCircularOrbitGame

/-! # A full-view pivot replacement criterion at the original fresh parameters -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Orbit
open GSWSampling Security Restriction RecursiveQuadraticParameters GSWQuadraticPreimageParameters

theorem levels (k : ℕ) : 0 < (native k).levels := by
  simp [native, scale]

variable {d l : ℕ → ℕ} (e : ∀ k, Fin (d k) ⊕ Fin (l k) ≃ Fin (dimension k))
  (D : ∀ k, ViewObserver k)

def trial (k : ℕ) := test (e k) (native k) (publicSamples k) (levels k) (D k)

noncomputable def cost (k : ℕ) := LearningWithErrors.realAdvantage
  (binary (d k) (count k) (narrow k))
  (NoiseFlooding.reduction (fresh k) (trial e D k))

noncomputable def pivotGap (k : ℕ) :=
  gap (e k) (native k) (publicSamples k) (levels k) (fresh k) (D k)

noncomputable def fullGap (k : ℕ) :=
  advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k)

theorem randomized_secure
    (hb : negligible (fun k ↦ ENNReal.ofReal (cost e D k))) :
    negligible (fun k ↦ ENNReal.ofReal
      ((real (native k) (dimension k) (publicSamples k) (fresh k) >>=
        randomize (e k) (native k) (publicSamples k) (levels k) (D k)).boolDistAdvantage
        (ideal (native k) (dimension k) (publicSamples k) >>= D k))) := by
  refine negligible_of_le ?_ (wide_negligible (r := d) (trial e D) hb)
  intro k
  apply ENNReal.ofReal_le_ofReal
  rw [advantage_eq_boolDistAdvantage]
  have he := Avoid.simulate (e k) (native k) (publicSamples k) (fresh k) _
    (stable (e k) (native k) (publicSamples k) (levels k) (D k))
  unfold Extrapolate.delta Extrapolate.score at he
  rw [probOutput_congr rfl (uniform_law (e k) (native k) (publicSamples k) (levels k) (D k))] at he
  exact (congrArg abs he).symm.le

theorem difference
    (hb : negligible (fun k ↦ ENNReal.ofReal (cost e D k)))
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k))) :
    negligible (fun k ↦ ENNReal.ofReal |fullGap D k - pivotGap e D k|) := by
  have h₁ := wide_negligible (r := d) (trial e D) hb
  have h₂ := wide_negligible (r := dimension)
    (fun k ↦ liftObserver (native k) (dimension k) (publicSamples k) (D k)) hz
  refine negligible_of_le ?_ (negligible_ofReal_add h₁ h₂)
  intro k
  exact ENNReal.ofReal_le_ofReal (comparison (e k) (native k) (publicSamples k)
    (levels k) (fresh k) (D k))

theorem circular_iff_pivots
    (hb : negligible (fun k ↦ ENNReal.ofReal (cost e D k)))
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (pivotGap e D k)) := by
  have h := difference e D hb hz
  change negligible (fun k ↦ ENNReal.ofReal (fullGap D k)) ↔ _
  constructor
  · intro hf
    refine negligible_of_le ?_ (negligible_ofReal_add hf h)
    intro k
    exact ENNReal.ofReal_le_ofReal (by linarith [neg_le_abs (fullGap D k - pivotGap e D k)])
  · intro hg
    refine negligible_of_le ?_ (negligible_ofReal_add hg h)
    intro k
    exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (fullGap D k - pivotGap e D k)])

end FormalProof4FHE.LWE.GSWOneCircular.Orbit
