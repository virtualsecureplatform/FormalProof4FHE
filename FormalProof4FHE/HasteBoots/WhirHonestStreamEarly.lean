module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamInstalledLaw
import all FormalProof4FHE.HasteBoots.WhirHonestRuleRisk
import all FormalProof4FHE.HasteBoots.WhirHonestWindowCalls

@[expose] public section
/-! Exclude the gate from the first group to identify both choices without a sampling premise. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamEarly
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

open WhirHonestInstalledState (pre)
open WhirHonestQueryState (decode)
open WhirHonestQuerySelector (program)
open WhirHonestWindowCalls (pick computed)
open WhirHonestParent (Early)
open WhirHonestAdaptivePlan (value)
open WhirFixedAssignment (compiled)
open WhirHonestSelectedVerifier (wrong)

theorem collector (h : Early l) :
    pre u recipes space aux l fields = collectState u recipes space aux l fields := by
  unfold pre collectState
  refine congrArg₂ (fun p f => WhirHonestPhaseReplay.collect p f) rfl ?_
  funext t
  unfold WhirHonestInstalledPacket.commit WhirHonestInstalledPacket.roots
    WhirHonestInstalledRoots.program
  rw [ite_eq_left h]
  rfl

theorem agreement (h : Early l) (w : World) :
    value (pick u recipes space aux l fields) w =
      value (program aux l u recipes space fields) w := by
  have eq := (computed w (pre u recipes space aux l fields) (decode u recipes space fields)).1
  rw [WhirHonestRuleRisk.decoded]
  refine eq.trans ?_
  rw [collector u recipes space aux l fields h]
  rfl

theorem actual (h : Early l) (w : World) :
    value (program aux l u recipes space fields) w =
      WhirHonestQuerySelector.installed aux l u w
        (WhirHonestQuerySampling.selected u recipes space aux l fields w) := by
  rw [← agreement u recipes space aux l fields h w]
  exact (computed w (pre u recipes space aux l fields) (decode u recipes space fields)).1.trans
    (WhirHonestInstalledState.exactState u recipes space aux l fields w)

theorem either (h : Early l) :
    law ({w | w ∈ WhirStatement.violation (compiled (value (pick u recipes space aux l fields) w))} ∪
      {w | w ∈ WhirStatement.violation
        (compiled (value (program aux l u recipes space fields) w))}) ≤ 1 / 2^78 := by
  simp only [agreement u recipes space aux l fields h,Set.union_self]
  exact WhirHonestStreamSemantic.statement u recipes space aux l fields

private theorem same (p r : OracleProgram.Program Fixed) (eq : ∀ w, value p w = value r w) :
    wrong p = wrong r := by
  ext w
  simp only [wrong,Set.mem_ofPred_eq,eq]

theorem outputs (h : Early l) :
    law (wrong (pick u recipes space aux l fields) ∪ wrong (program aux l u recipes space fields)) ≤
      5 / 2^83 := by
  rw [same _ _ (agreement u recipes space aux l fields h),Set.union_self,← WhirHonestRuleRisk.same]
  exact WhirHonestStreamClaims.output u recipes space aux l fields

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamEarly
