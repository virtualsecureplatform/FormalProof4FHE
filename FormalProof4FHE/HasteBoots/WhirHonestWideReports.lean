module
public import FormalProof4FHE.HasteBoots.WhirHonestWideOutput

@[expose] public section
/-! Deduce the short report window from accepted stage sizes and the configured budget. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWideReports
open MeasureTheory
open WhirFixedAssignment (Fixed)
noncomputable section
open WhirHonestQueryRule (verifier)

open WhirHonestAdaptivePlan (value)
open InputIndexedOracle NativeTranscript
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open NativeRootMessage (Digest)
open WhirHonestRuleRisk (violation)

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

open WhirHonestMeasuredRelease (Reported)

theorem fits (cap : u.base.budget ≤ 13031248791810) (w : World)
    (ok : value (verifier u recipes space aux l fields) w ≠ none) :
    WhirHonestShortRelease.fits u l := by
  have size := WhirHonestWideOutput.acceptedSizes u recipes space aux l fields w ok
  have roots := WhirHonestWideDimensions.roots l
  have requests := WhirHonestWideLookup.requests_le u
  apply WhirHonestShortRelease.dimensions
  omega

theorem reports (cap : u.base.budget ≤ 13031248791810) :
    law {w | value (verifier u recipes space aux l fields) w ≠ none ∧
      ¬ Reported u recipes space aux l fields w} ≤ 1 / 2^80 := by
  by_cases yes : ∃ w, value (verifier u recipes space aux l fields) w ≠ none
  · obtain ⟨w,ok⟩ := yes
    exact WhirHonestShortRelease.reports u recipes space aux l fields
      (fits u recipes space aux l fields cap w ok)
  · refine (measure_mono (t := ∅) ?_).trans (measure_empty.le.trans bot_le)
    exact fun v bad => False.elim (yes ⟨v,bad.1⟩)

theorem selector :
    law (WhirHonestSelectedVerifier.wrong
      (WhirHonestQuerySelector.program aux l u recipes space fields)) ≤ 1 / 2^79 := by
  rw [← WhirHonestRuleRisk.same]
  exact WhirHonestWideOutput.output u recipes space aux l fields

end
end FormalProof4FHE.HasteBoots.WhirHonestWideReports
