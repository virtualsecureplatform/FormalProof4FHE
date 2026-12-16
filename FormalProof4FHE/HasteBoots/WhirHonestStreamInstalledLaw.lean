module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamInstalledTruth
import all FormalProof4FHE.HasteBoots.WhirHonestStreamSemantic

@[expose] public section
/-! One failure event for the full installed statement, both measurements and all registered claims. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamInstalledLaw
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirHonestQueryState (collectState)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirLifetimeSearch (path)
open WhirSharedMachine (history)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

open WhirHonestStreamInstalledTruth (selected original)
open WhirHonestStreamSemantic (certified compare sub)
open WhirHonestStreamPass (Pass)
open WhirHonestStreamInstalledJoint (Complete)
open WhirHonestAdaptivePlan (value)
open WhirFixedAssignment (compiled)
open WhirHonestWindowCalls (pick)

def bad : Set World := {w | Pass u recipes space aux l fields w ∧
  ¬ (Complete u recipes space aux l fields w ∧ certified (selected u recipes space aux l fields w) w)}

theorem joint : law (bad u recipes space aux l fields) ≤ 1 / 2^78 := by
  refine (measure_mono ?_).trans (WhirHonestStreamInstalledJoint.joint u recipes space aux l fields)
  rintro w ⟨hit,no⟩
  exact ⟨hit,fun good => no ⟨good,original u recipes space aux l fields w hit good.2⟩⟩

theorem statement :
    law {w | w ∈ WhirStatement.violation (selected u recipes space aux l fields w)} ≤ 1 / 2^78 := by
  refine (measure_mono ?_).trans (joint u recipes space aux l fields)
  exact compare (selected u recipes space aux l fields) (Pass u recipes space aux l fields)
    (Complete u recipes space aux l fields) (fun _ => Iff.rfl)

theorem installed :
    law {w | w ∈ WhirStatement.violation (compiled (WhirHonestQuerySelector.installed aux l u w
      (WhirHonestQuerySampling.selected u recipes space aux l fields w)))} ≤ 1 / 2^78 := by
  simp only [WhirHonestStreamInstalledTruth.installed]
  exact statement u recipes space aux l fields

theorem audit :
    law {w | w ∈ WhirStatement.violation
      (compiled (value (pick u recipes space aux l fields) w))} ≤ 1 / 2^78 := by
  simp only [WhirHonestStreamInstalledTruth.pick]
  exact statement u recipes space aux l fields

theorem inconsistent :
    law {w | w ∈ WhirPbsRelation.inconsistent
      (compiled (value (pick u recipes space aux l fields) w))} ≤ 1 / 2^78 := by
  refine (measure_mono ?_).trans (audit u recipes space aux l fields)
  exact sub (fun w => compiled (value (pick u recipes space aux l fields) w))

theorem either :
    law ({w | w ∈ WhirStatement.violation (compiled (value (pick u recipes space aux l fields) w))} ∪
      {w | w ∈ WhirStatement.violation
        (compiled (value (WhirHonestQuerySelector.program aux l u recipes space fields) w))}) ≤
        1 / 2^77 := by
  refine (measure_union_le _ _).trans ((add_le_add (audit u recipes space aux l fields)
    (WhirHonestStreamSemantic.statement u recipes space aux l fields)).trans ?_)
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamInstalledLaw
