module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamSplitRequest

@[expose] public section
/-! Remove the byte cap for the routed verifier and expose the remaining selection term. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamSplitSelection
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirHonestAdaptivePlan (value result)
open WhirHonestStreamDesign (Request audit)
open WhirHonestGateTable (Checked inputs)
open WhirHonestQueryInputs (fixed plans space)
open WhirHonestFourRoots (Roots)
open WhirHonestCommitPlan (Fields)
open WhirHonestLayout (Layout)
open WhirHonestStreamAdvice (Advice)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
noncomputable section

open MeasureTheory
open WhirHonestStreamRouting (program)
open WhirHonestStreamVerdict (loss)
open WhirHonestAdaptivePlan (cost)
open WhirHonestNonceScope (Early)
open WhirHonestWireTrees (Good)

variable {X : Type} (p : Program X) (s : Checked) (a : Advice) (l : Layout)
    (f : X → Roots → Fields s.design.c.index s.design.c.k) (i : X → Bool)

open WhirHonestStreamEightyGame (submit verify localBound)
open WhirHonestStreamEightyPublic (correct submitted)
open WhirHonestStreamSplitProgram (freeze eligible replay ordinary retained automatic)
open WhirHonestStreamSplitMass (mix overlap)
open WhirHonestStreamSplitLaw (budget average)
open WhirLifetimeSearch (path)

open WhirHonestStreamSplitBias (extra neutral selects)
open WhirHonestStreamSplitPool (possible)
open WhirHonestStreamSplitForce (partialTape)
open WhirSelectionBias (force)

variable (keep : Input → Prop)

def failure (x : X) := loss (verify s a l f i x)

theorem residual (bad : ¬ correct s) :
    law {w | eligible keep (path p w) ∧ value (submit p s a l f i) w ≠ none} ≤
      1 / 2^80 + extra keep p (eligible keep) (verify s a l f i) (failure s a l f i) := by
  refine (measure_mono ?_).trans ((WhirHonestStreamSplitBias.bound keep p (eligible keep)
    (verify s a l f i) (failure s a l f i) (WhirHonestStreamSplitAudit.stable s a l f i)).trans
      (add_le_add (WhirHonestStreamSplitAudit.independent p s a l f i keep) le_rfl))
  rintro w ⟨ok,h⟩
  refine ⟨ok,?_⟩
  obtain ⟨u,hit⟩ := Option.ne_none_iff_exists'.mp h
  have m : w ∈ loss (submit p s a l f i) := by
    by_contra safe
    have truth := (WhirHonestStreamEightyGame.accepted p s a l f i w u hit safe).2
    rw [submitted p s a l f i w u hit] at truth
    exact bad truth
  obtain ⟨v,hit',no⟩ := m
  rw [submit,result] at hit'
  exact ⟨v,hit',no⟩

theorem unbiased (bad : ¬ correct s)
    (h : ∀ r ∈ possible p (eligible keep) (verify s a l f i) (failure s a l f i), ∀ w,
      selects p (eligible keep) (verify s a l f i) (failure s a l f i) r (force r w) →
      selects p (eligible keep) (verify s a l f i) (failure s a l f i) r (partialTape keep r w)) :
    law {w | eligible keep (path p w) ∧ value (submit p s a l f i) w ≠ none} ≤ 1 / 2^80 := by
  simpa only [neutral keep p _ _ _ h,add_zero] using residual p s a l f i keep bad

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamSplitSelection
