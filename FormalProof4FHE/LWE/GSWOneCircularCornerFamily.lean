import FormalProof4FHE.LWE.GSWOneCircularCornerGame

/-! # Independent signed unit shifts on one quarter of the pairs in expectation -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Corner
open GSWSampling Security Restriction RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {d l : ℕ → ℕ} (e : ∀ k, Fin (d k) ⊕ Fin (l k) ≃ Fin (dimension k))
  (D : ∀ k, ViewObserver k)

def trial (k : ℕ) := simulate (quarter _ _) (e k) (native k) (publicSamples k) (D k)

noncomputable def cost (k : ℕ) := LearningWithErrors.realAdvantage
  (binary (d k) (count k) (narrow k))
  (NoiseFlooding.reduction (fresh k) (trial e D k))

noncomputable def quarterGap (k : ℕ) :=
  gap (quarter _ _) (e k) (native k) (publicSamples k) (fresh k) (D k)

noncomputable def fullGap (k : ℕ) :=
  advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k)

theorem difference
    (hb : negligible (fun k ↦ ENNReal.ofReal (cost e D k)))
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k))) :
    negligible (fun k ↦ ENNReal.ofReal |fullGap D k - quarterGap e D k|) := by
  have h₁ := wide_negligible (r := d) (trial e D) hb
  have h₂ := wide_negligible (r := dimension)
    (fun k ↦ liftObserver (native k) (dimension k) (publicSamples k) (D k)) hz
  refine negligible_of_le ?_ (negligible_ofReal_add h₁ h₂)
  intro k
  exact ENNReal.ofReal_le_ofReal (comparison (quarter _ _) (e k) (native k) (publicSamples k)
    (fresh k) (D k) quarter_valid)

theorem circular_iff_quarter
    (hb : negligible (fun k ↦ ENNReal.ofReal (cost e D k)))
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (quarterGap e D k)) := by
  have h := difference e D hb hz
  change negligible (fun k ↦ ENNReal.ofReal (fullGap D k)) ↔ _
  constructor
  · intro hf
    refine negligible_of_le ?_ (negligible_ofReal_add hf h)
    intro k
    exact ENNReal.ofReal_le_ofReal (by linarith [neg_le_abs (fullGap D k - quarterGap e D k)])
  · intro hg
    refine negligible_of_le ?_ (negligible_ofReal_add hg h)
    intro k
    exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (fullGap D k - quarterGap e D k)])

end FormalProof4FHE.LWE.GSWOneCircular.Corner
