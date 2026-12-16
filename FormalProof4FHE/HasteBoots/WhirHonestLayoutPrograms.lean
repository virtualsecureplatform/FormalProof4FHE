module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamAdvice
public import FormalProof4FHE.HasteBoots.WhirHonestLayoutCodes

@[expose] public section
/-! Changing unobserved ordering entries leaves both shared-oracle programs unchanged. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestLayoutPrograms
open InputIndexedOracle NativeTranscript
open WhirHonestLayoutCodes
open WhirHonestLayout (Layout)
open WhirHonestParent (Early)
open WhirGroupSlots (Row Blocks)
open NativeRootMessage (Digest)
open WhirHonestRootSelector.Row (merkle finish selector)
open WhirHonestDrawRoots (one)
open WhirOodBinding (Auxiliary)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestCommitPlan (Fields)
noncomputable section

variable {a b : Layout} (e : code a = code b)
include e

private theorem early : Early a → Early b := by
  intro h j hj
  rw [← widths e] at hj
  rw [← orders e 0 j hj]
  exact h j hj

private theorem tree (ctx : Digest) (rows : Blocks) (i : Row) :
    merkle a ctx rows i = merkle b ctx rows i := by
  unfold merkle
  rw [← widths e]
  congr 1
  funext x j
  rw [orders e i _ j.isLt]

private theorem select : selector a = selector b := by
  funext ctx rows i
  unfold selector finish
  rw [tree e,widths e,slots e]

private theorem draw : one a = one b := by
  funext ctx rows i
  unfold one finish
  rw [tree e,widths e,slots e]

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H)
    (fields : Roots → Fields u.base.index u.base.k)

theorem installed :
    WhirHonestWindowCalls.pick u recipes space aux a fields =
    WhirHonestWindowCalls.pick u recipes space aux b fields := by
  have eq := propext (Iff.intro (early e) (early e.symm))
  unfold WhirHonestWindowCalls.pick WhirHonestInstalledState.pre
    WhirHonestQueryPhases.record WhirHonestQueryPhases.initial WhirHonestRootSchedule.pick
    WhirHonestFourRoots.program WhirHonestInstalledPacket.commit WhirHonestInstalledPacket.roots
    WhirHonestInstalledRoots.program WhirHonestInstalledRoots.allRows WhirHonestDrawRoots.schedule
  by_cases ha : Early a
  · simp only [select e,draw e,ite_eq_left ha,ite_eq_left (early e ha)]
  · have hb : ¬ Early b := eq ▸ ha
    simp only [select e,draw e,ite_eq_right ha,ite_eq_right hb]

theorem transcript :
    WhirHonestQuerySelector.program aux a u recipes space fields =
    WhirHonestQuerySelector.program aux b u recipes space fields := by
  unfold WhirHonestQuerySelector.program WhirHonestQuerySchedule.program
    WhirHonestAdaptivePlan.pick WhirHonestFixedSampling.program WhirHonestRootSchedule.pick
    WhirHonestFourRoots.program WhirHonestQuerySelector.nextStep WhirHonestQuerySelector.resume
    WhirHonestQuerySelector.choose WhirHonestDrawRoots.schedule
  simp only [select e,draw e]

end
end FormalProof4FHE.HasteBoots.WhirHonestLayoutPrograms
