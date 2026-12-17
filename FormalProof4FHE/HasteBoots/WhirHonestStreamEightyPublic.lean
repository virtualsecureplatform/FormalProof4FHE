module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamEightyMachine
import all FormalProof4FHE.HasteBoots.WhirHonestStreamInstalledGate
import FormalProof4FHE.HasteBoots.WhirHonestLayoutCost

@[expose] public section
/-! Bind any successful audit to the original public PBS statement on both paths. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamEightyPublic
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

open WhirHonestWideSelection (installed selector)
open WhirHonestStreamEightyGame (submit verify permitted)
open WhirHonestStreamEighty (valid)
open WhirHonestStreamPrelude (Plan run)
open WhirHonestStreamFrontPrelude (early clean commands)

private theorem installedClaim (u : Fixed) (recipes : Digest → InputPlan u)
    (space : ∀ r, WhirHonestRegistryPlacement.Within u r (recipes r).base)
    (g : Roots → Fields u.base.index u.base.k) (w : World) :
    (value (WhirHonestWindowCalls.pick u recipes space a.aux l g) w).claim = u.claim := by
  rw [WhirHonestWindowCalls.pick,result]
  exact WhirHonestQueryState.claim u recipes space g _

theorem binding (r : Request) (w : World) (u : Fixed)
    (hit : value (audit r) w = some u) : u.claim = r.table.design.claim := by
  unfold audit installed selector WhirHonestGateVerifier.guard at hit
  split at hit <;> split at hit
  · rw [(WhirHonestStreamInstalledGate.accepted _ w u hit).1]
    exact installedClaim _ _ _ _ _ _ w
  · cases hit
  · rw [(WhirHonestStreamInstalledGate.accepted _ w u hit).1]
    exact (WhirHonestLayoutCost.bounded _ _ _ _ _ _ w).1
  · cases hit

theorem submitted (w : World) (u : Fixed) (hit : value (submit p s a l f i) w = some u) :
    u.claim = s.design.claim := by
  rw [submit,result,verify] at hit
  split at hit
  · exact binding _ w u hit
  · cases hit

def correct (b : Checked) :=
  b.design.claim.output = WhirPbsRelation.result b.design.claim ∧
  WhirHonestStreamTruth.canonical b.design.claim

theorem publicClaim :
    ∃ e : Set World, law e ≤ 1 / 2^80 ∧ ∀ w ∉ e, permitted p w → ∀ u,
      value (submit p s a l f i) w = some u → u.claim = s.design.claim ∧
        WhirHonestStreamSemantic.certified (compiled u) w ∧ correct s := by
  obtain ⟨e,se,he⟩ := WhirHonestStreamEightyGame.certificate p s a l f i
  refine ⟨e,se,?_⟩
  intro w out ok u hit
  obtain ⟨cert,truth⟩ := he w out ok u hit
  have eq := submitted p s a l f i w u hit
  rw [eq] at truth
  exact ⟨eq,cert,truth⟩

theorem falseAcceptance (t : Plan X (2^24)) (bad : ¬ correct s) :
    law {w | value (submit (run t) s a l f i) w ≠ none} ≤ 1 / 2^80 := by
  obtain ⟨e,se,he⟩ := publicClaim (run t) s a l f i
  refine (measure_mono ?_).trans se
  intro w hit
  by_contra out
  obtain ⟨u,h⟩ := Option.ne_none_iff_exists'.mp hit
  exact bad (he w out ⟨fun o m => early t (WhirSharedMachine.shared w) o m,
    clean t w,commands t w⟩ u h).2.2

open WhirHonestStreamEightyScope (clear)
open WhirHonestStreamEightyMachine (forged)

variable {S : Type} (step : S → OracleMachine.Command S X) (start : S)

/-- An acceptance at any eligible stopping time, regardless of the chosen output assignment. -/
def accepts : Set World := {w | ∃ n ≤ 2^42,
  clear (OracleMachine.take step n start) w ∧ Good w (OracleMachine.take step n start) ∧
  ∃ x, value (OracleMachine.take step n start) w = .inr x ∧
    value (verify s a l f i x) w ≠ none}

theorem covered (bad : ¬ correct s) :
    accepts s a l f i step start ⊆ forged step start s a l f i := by
  rintro w ⟨n,le,ok,good,x,done,hit⟩
  obtain ⟨u,yes⟩ := Option.ne_none_iff_exists'.mp hit
  refine ⟨n,le,ok,good,x,done,u,yes,?_⟩
  rintro ⟨_,truth⟩
  have eq := submitted (.pure x) s a l f i w u (by rw [submit,result]; exact yes)
  rw [eq] at truth
  exact bad truth

theorem randomized {T : Type} [Fintype T] (weight : T → ENNReal) (total : ∑ t, weight t = 1)
    (machine : T → S → OracleMachine.Command S X) (init : T → S)
    (headers : T → X → Roots → Fields s.design.c.index s.design.c.k)
    (install : T → X → Bool) (bad : ¬ correct s) :
    ∑ t, weight t * law (accepts s a l (headers t) (install t) (machine t) (init t)) ≤
      1 / 2^80 := by
  refine (Finset.sum_le_sum ?_).trans
    (WhirHonestStreamEightyMachine.randomized s a l weight total machine init headers install)
  intro t _
  exact mul_le_mul' le_rfl (measure_mono (covered s a l _ _ _ _ bad))

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamEightyPublic
