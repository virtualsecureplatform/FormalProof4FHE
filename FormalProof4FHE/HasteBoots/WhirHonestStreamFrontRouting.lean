module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamFrontLaw

@[expose] public section
/-! Transfer the shared-history bound to the original routed verifier. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamFrontRouting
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

open WhirGroundQueries (answer)
open WhirHonestStreamFrontPass (selectedCase)
open WhirHonestWideSelection (installed selector)

def route (x : X) : Request := ⟨s,a,l,f x,i x⟩

private theorem chosen (w : World) (fail : w ∈ loss (program p (route s a l f i))) :
    w ∈ loss (audit (route s a l f i (answer p w))) := by
  obtain ⟨u,hit,no⟩ := fail
  rw [program,result] at hit
  exact ⟨u,hit,no⟩

private theorem dispatch (u : Fixed) (recipes : Digest → InputPlan u)
    (space : ∀ r, WhirHonestRegistryPlacement.Within u r (recipes r).base)
    (g : X → Roots → Fields u.base.index u.base.k) (w : World)
    (h : w ∈ loss (if i (answer p w) then
      WhirHonestSelectedVerifier.audit (WhirHonestWindowCalls.pick u recipes space a.aux l (g (answer p w)))
      else WhirHonestSelectedVerifier.audit
        (WhirHonestQuerySelector.program a.aux l u recipes space (g (answer p w))))) :
    w ∈ WhirStatement.violation (selectedCase u recipes space a.aux l p g i w) := by
  unfold selectedCase
  rw [WhirHonestStreamFront.state u recipes space a.aux l p g i w]
  simp only [WhirHonestStreamFrontEvidence.output,WhirHonestStreamFront.branch]
  split at h
  · rename_i eq
    rw [ite_eq_left eq]
    have bad := (WhirHonestStreamVerdict.selected _ w).mp h
    rw [WhirHonestStreamInstalledTruth.pick] at bad
    exact bad
  · rename_i eq
    rw [ite_eq_right eq]
    have bad := (WhirHonestStreamVerdict.selected _ w).mp h
    rw [WhirHonestStreamReport.same] at bad
    exact bad

private theorem unguard (b c : Bool) (ok : b = true) (w : World)
    (left right : b = true → Program (Option Fixed))
    (h : w ∈ loss (if c then WhirHonestGateVerifier.guard b left
      else WhirHonestGateVerifier.guard b right)) :
    w ∈ loss (if c then left ok else right ok) := by
  simpa only [WhirHonestGateVerifier.guard,dite_eq_left ok] using h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem violation (ok : s.ready = true) (w : World)
    (fail : w ∈ loss (program p (route s a l f i))) :
    let t := inputs s ok
    w ∈ WhirStatement.violation (selectedCase (fixed t) (plans t) (space t) a.aux l p f i w) := by
  intro t
  have h := chosen p s a l f i w fail
  unfold audit installed selector at h
  have hit := unguard _ _ ok w _ _ h
  exact dispatch p a l i (fixed t) (plans t) (space t) f w hit

theorem statement (hp : Early p) :
    law {w | Good w p ∧ cost p w ≤ 2^42 ∧ w ∈ loss (program p (route s a l f i))} ≤ 1 / 2^78 := by
  by_cases ok : s.ready = true
  · let t := inputs s ok
    refine (measure_mono ?_).trans (WhirHonestStreamFrontLaw.statement
      (fixed t) (plans t) (space t) a.aux l p f i hp)
    rintro w ⟨good,le,fail⟩
    exact ⟨good,.inr le,violation p s a l f i ok w fail⟩
  · refine (measure_mono (t := ∅) ?_).trans (by rw [measure_empty]; exact zero_le)
    rintro w ⟨_,_,fail⟩
    obtain ⟨u,hit,_⟩ := chosen p s a l f i w fail
    exact (ok (WhirHonestStreamSchemaKeys.ready (route s a l f i (answer p w)) w
      (Option.ne_none_iff_exists'.mpr ⟨_,hit⟩))).elim

theorem bounded (hp : Early p) (clean : ∀ w, Good w p) (le : ∀ w, cost p w ≤ 2^42) :
    law (loss (program p (route s a l f i))) ≤ 1 / 2^78 :=
  by
    refine (measure_mono ?_).trans (statement p s a l f i hp)
    exact fun w bad => ⟨clean w,le w,bad⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamFrontRouting
