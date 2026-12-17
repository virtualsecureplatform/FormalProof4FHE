module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamFrontPrelude
import all FormalProof4FHE.HasteBoots.WhirHonestWindowOutput

@[expose] public section
/-! Full soundness and canonical PBS output for bounded histories on the same oracle. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamEighty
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

open WhirHonestStreamFrontRouting (route violation)
open WhirHonestStreamFrontPass (selectedCase)
open WhirHonestStreamEightyPrice (window)
open WhirHonestWideInstalled (allowance)
open WhirHonestStreamPrelude (Plan run)
open WhirHonestStreamFrontPrelude (early clean commands)

private theorem fit (u : Fixed) (recipes : Digest → InputPlan u)
    (space : ∀ r, WhirHonestRegistryPlacement.Within u r (recipes r).base)
    (g : X → Roots → Fields u.base.index u.base.k) (w : World)
    (size : u.base.rl + u.base.rr ≤ 1199467160535) (le : cost p w ≤ 2^42)
    (fail : w ∈ WhirStatement.violation (selectedCase u recipes space a.aux l p g i w)) :
    cost p w + allowance u l 8 + u.base.budget ≤ window := by
  obtain ⟨x,y,z,hit,_⟩ := fail
  have ok : WhirHonestStreamFrontPass.pass u recipes space a.aux l p g i w :=
    Option.ne_none_iff_exists'.mpr ⟨_,hit⟩
  have test := WhirHonestWindowOutput.check (selectedCase u recipes space a.aux l p g i w) w ok
  unfold selectedCase WhirHonestStreamFrontEvidence.output WhirHonestQueryState.decode at test
  rw [WhirHonestQueryState.static_guard] at test
  have cap := ((WhirGuardedWitness.exact_check u.base.l u.base.z u.base.d
    u.base.budget u.base.n).mp test).1
  unfold allowance window
  rw [WhirHonestShortRelease.formula]
  have := WhirHonestWideInstalled.extra_le l
  have roots := WhirHonestWideDimensions.roots l
  have requests := WhirHonestWideLookup.requests_le u
  omega

def sized (b : Checked) := b.design.c.rl + b.design.c.rr ≤ 1199467160535

theorem eligible (hp : Early p) (size : sized s) :
    law {w | Good w p ∧ cost p w ≤ 2^42 ∧ w ∈ loss (program p (route s a l f i))} ≤ 1 / 2^80 := by
  by_cases ok : s.ready = true
  · let t := inputs s ok
    refine (measure_mono ?_).trans (WhirHonestStreamFrontLaw.standard
      (fixed t) (plans t) (space t) a.aux l p f i hp)
    rintro w ⟨good,le,fail⟩
    have bad := violation p s a l f i ok w fail
    exact ⟨good,fit p a l i (fixed t) (plans t) (space t) f w size le bad,bad⟩
  · refine (measure_mono (t := ∅) ?_).trans (by rw [measure_empty]; exact zero_le)
    rintro w ⟨_,_,u,hit,_⟩
    rw [program,result] at hit
    exact (ok (WhirHonestStreamSchemaKeys.ready (route s a l f i (value p w)) w
      (Option.ne_none_iff_exists'.mpr ⟨_,hit⟩))).elim

variable (t : Plan X (2^24))

theorem statement (size : sized s) :
    law (loss (program (run t) (route s a l f i))) ≤ 1 / 2^80 := by
  refine (measure_mono ?_).trans (eligible (run t) s a l f i (early t) size)
  exact fun w h => ⟨clean t w,commands t w,h⟩

def valid (u : Fixed) (w : World) :=
  WhirHonestStreamSemantic.certified (compiled u) w ∧
  u.claim.output = WhirPbsRelation.result u.claim ∧ WhirHonestStreamTruth.canonical u.claim

theorem certificate (size : sized s) :
    ∃ e : Set World, law e ≤ 1 / 2^80 ∧ ∀ w ∉ e, ∀ u,
      value (program (run t) (route s a l f i)) w = some u → valid u w := by
  refine ⟨_,statement s a l f i t size,?_⟩
  intro w safe u hit
  rw [program,result] at hit
  have cert := WhirHonestStreamVerdict.certified _ u w hit (by
    rintro ⟨v,h,bad⟩
    exact safe ⟨v,by rw [program,result]; exact h,bad⟩)
  refine ⟨cert,?_⟩
  obtain ⟨x,_,_,_,_,all⟩ := cert
  exact all u.claim (WhirPbsCase.registered (WhirPbsAssignment.request (WhirFixedAssignment.assignment u)) x)

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamEighty
