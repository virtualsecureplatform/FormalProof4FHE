module
public import FormalProof4FHE.HasteBoots.WhirHonestMeasuredSelection
import all FormalProof4FHE.HasteBoots.WhirHonestWindowOutput
import all FormalProof4FHE.HasteBoots.WhirHonestInstalledRisk

public import FormalProof4FHE.HasteBoots.WhirHonestCommandCut
public import FormalProof4FHE.HasteBoots.WhirHonestWindowCalls

@[expose] public section
/-! Apply the cutoff to the two selectors using their respective observed transcripts. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStoppedSelection

open WhirHonestQueryRule (verifier)
open WhirHonestAdaptivePlan (value)
open InputIndexedOracle NativeTranscript
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open NativeRootMessage (Digest)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

open WhirHonestAdaptivePlan (cost)
open MeasureTheory
open WhirHonestSelectedVerifier (incorrect audit wrong)
open WhirHonestCommandCut (stop)
open WhirHonestLogCount (count width)
open WhirAcceptTransfer (event flagged)

open WhirHonestMeasuredSelection (test bound)
open WhirHonestQueryState (State decode preflight collectState)
open WhirHonestPhaseReplay (Records exec)
open WhirHonestWindowCalls (pick)
open WhirHonestQuerySelector (program)
open WhirHonestInstalledState (pre)
open OracleProgram (Program)

def stopped (f : Program Fixed) := stop (audit f) (2^46)

theorem same (f : Program Fixed) :
    event (stopped f) incorrect = {w | w ∈ wrong f ∧ cost (audit f) w ≤ 2^46} := by
  rw [WhirHonestSelectedVerifier.wrong_eq]
  ext w
  change (∃ a, value (stopped f) w = some a ∧ incorrect a) ↔
    (∃ a, value (audit f) w = some a ∧ incorrect a) ∧ cost (audit f) w ≤ 2^46
  simp only [stopped,WhirHonestCommandCut.accept]
  exact ⟨fun ⟨a,⟨le,ok⟩,bad⟩ => ⟨⟨a,ok,bad⟩,le⟩,
    fun ⟨⟨a,ok,bad⟩,le⟩ => ⟨a,⟨le,ok⟩,bad⟩⟩

private theorem records (p : Program State) (d : State → Fixed) :
    Records (OracleProgram.bind p (fun t => .pure (d t))) p d := by
  intro w
  unfold exec
  rw [OracleProgram.run_bind,ObservationReplay.run_bind]
  rw [show ∀ a : Fixed, (OracleProgram.run (.pure a) (WhirSharedMachine.shared w)).run = (a,[])
    from fun _ => rfl,List.append_nil]

private theorem decodeValue (p : Program State) (f : Program Fixed) (d : State → Fixed)
    (front : Records f p d) (w : World) : d (value p w) = value f w :=
  (congrArg Prod.fst (front w)).symm

private theorem countEq (p : Program (Option Unit)) (f : Program (Option Fixed)) (w : World)
    (eq : exec p w = (WhirHonestQueryRule.erase (exec f w).1,(exec f w).2)) :
    cost p w = cost f w := congrArg (fun x => x.2.length) eq

theorem protect (p : Program State) (f : Program Fixed)
    (guard : WhirHonestNonceScope.Guarded p)
    (front : Records f p (decode u recipes space fields)) :
    law (event (stopped f) incorrect) ≤ 1 / 2^81 := by
  rw [same]
  have eq (w : World) : decode u recipes space fields (value p w) = value f w :=
    decodeValue p f _ front w
  rcases Set.eq_empty_or_nonempty (wrong f) with empty|⟨w,bad⟩
  · simp [empty]
  have pass := WhirHonestWindowOutput.check (WhirFixedAssignment.compiled (value f w)) w bad.2
  rw [← eq] at pass
  unfold decode at pass
  rw [WhirHonestQueryState.static_guard] at pass
  refine (measure_mono ?_).trans (bound u recipes space fields p guard pass)
  rintro v ⟨fail,small⟩
  obtain ⟨ne,ok⟩ := WhirHonestInstalledRisk.unpack u recipes space fields
    (value p v) v _ (eq v) fail
  refine ⟨ne,?_,?_⟩
  · rw [WhirHonestAdaptivePlan.result]
    exact ok
  · have run := WhirHonestPhaseReplay.continueWith front
      (f := WhirHonestSelectedVerifier.check) (g := test u recipes space fields)
      WhirHonestQueryRule.erase
      (fun t => WhirHonestQueryRule.verified u
        (WhirHonestQueryPhases.read u recipes space fields t.1) t.2 pass) v
    exact (countEq _ (audit f) v run).le.trans small

theorem installed : law (event (stopped (pick u recipes space aux l fields)) incorrect) ≤ 1 / 2^81 :=
  protect u recipes space fields (pre u recipes space aux l fields) _
    (WhirHonestInstalledState.guarded u recipes space aux l fields) (records _ _)

theorem selector : law (event (stopped (program aux l u recipes space fields)) incorrect) ≤ 1 / 2^81 :=
  protect u recipes space fields (collectState u recipes space aux l fields) _
    (WhirHonestNonceState.guarded u recipes space aux l fields)
    (WhirHonestQueryState.exact_state u recipes space aux l fields)

theorem threshold :
    let bad := flagged (stopped (pick u recipes space aux l fields)) incorrect
    count bad * 2^81 ≤ 256 ^ width bad :=
  WhirHonestCommandCut.threshold _ _ 81 (installed u recipes space aux l fields)

end
end FormalProof4FHE.HasteBoots.WhirHonestStoppedSelection
