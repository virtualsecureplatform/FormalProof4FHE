module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeCoverage

@[expose] public section
/-! Charge an adaptive choice before the selected replay. The complete
stage history is still visible within the fixed clear-event budget. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeExposure
open InputIndexedOracle NativeTranscript
open WhirHonestStreamDesign (Request)
open WhirHonestCompleteCollect (base)
open WhirHonestCompleteCoverage (covered)
open WhirHonestCompleteFinal (logOf)
open WhirHonestQueryInputs (fixed plans space)
open WhirHonestNativeCoverage (replay logged)
open WhirHonestNativeBounds (Shape work)
open WhirHonestAdaptivePlan (value cost)
open WhirLookupRegistration (monitor monitored)
open WhirSharedMachine (shared history)
open OracleProgram (Program)
noncomputable section

variable (r : Request) (ok : r.table.ready = true)
theorem charge (s : Shape r ok) (w : World) :
    cost (replay r ok) w ≤ 2^45 := by
  have fst : WhirHonestRecipeSelection.FirstOnly r.layout := by
    rw [s.mode]; exact WhirHonestRecipeSelection.single
  refine (WhirHonestQuerySampling.report (fixed (base r ok)) (plans (base r ok))
    (space (base r ok)) r.advice.aux r.layout r.fields w fst).2.1.trans ?_
  let c := WhirHonestCompleteSize.config r ok
  change WhirHonestJointHistory.limit c.fuel (WhirHonestFourRoots.budget r.layout)
    c.br c.ks c.rl c.rr ≤ 2^45
  have fuel : c.fuel = 9 := s.fuel
  have rl : c.rl ≤ 2^39 := s.rl
  have rr : c.rr ≤ 2^39 := s.rr
  unfold WhirHonestJointHistory.limit WhirHonestProducerCost.budget
  rw [fuel,s.mode,WhirHonestFourRoots.standalone]
  have := work c.br
  have := work c.ks
  omega

variable {A : Type} (p : Program A) (next : A → Request)
    (yes : ∀ i, (next i).table.ready = true)

def follow := OracleProgram.bind p fun i => monitor (replay (next i) (yes i)) fun _ _ => ()

private theorem full {B : Type} (q : Program B) (w : World) (le : cost q w ≤ 2^46) :
    logOf q w = (OracleProgram.run q (shared w)).run.2 := by
  unfold logOf history
  simp only [OracleProgramMachine.take_run,(WhirPrefixCongruence.prefix_data _ _ _).1]
  exact List.take_of_length_le le

private theorem suffix {B : A → Type} (q : ∀ i, Program (B i)) (w : World)
    (small : cost p w ≤ 2^45) (le : cost (q (value p w)) w ≤ 2^45) :
    (logOf (q (value p w)) w).Sublist
      (logOf (OracleProgram.bind p fun i => monitor (q i) fun _ _ => ()) w) := by
  have total : cost (OracleProgram.bind p fun i => monitor (q i) fun _ _ => ()) w ≤ 2^46 := by
    rw [WhirHonestAdaptivePlan.charge]
    unfold cost
    rw [monitored]
    exact Nat.add_le_add small le
  rw [full _ w (le.trans (by decide)),full _ w total,OracleProgram.run_bind,
    ObservationReplay.run_bind,monitored]
  exact List.sublist_append_right _ _

theorem included (w : World) (small : cost p w ≤ 2^45)
    (s : Shape (next (value p w)) (yes (value p w))) :
    covered (next (value p w)) (yes (value p w)) w (logOf (follow p next yes) w) := by
  have sub := suffix p (fun i => replay (next i) (yes i)) w small (charge _ _ s w)
  exact List.Sublist.trans (logged _ _ s w) sub

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeExposure
