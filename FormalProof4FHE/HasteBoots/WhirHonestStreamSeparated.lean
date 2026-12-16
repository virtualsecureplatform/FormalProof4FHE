module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamSplit

@[expose] public section
/-! Adaptive checked PBS output and full-statement soundness with deterministic domain separation. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamSeparated
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program run)
open WhirHonestStreamDesign (Request audit)
open WhirHonestStreamVerdict (bad risk certified determined)
open WhirHonestStreamEncoding (rename prep escape domain execution reserved unchanged)
open WhirHonestStreamSplit (adaptive)
open WhirHonestStreamCache (keys)
open WhirHonestStreamTruth (valid)
open WhirHonestAdaptivePlan (value result)
open WhirHonestSelectedVerifier (incorrect)
open WhirAcceptTransfer (event)
open WhirLifetimeSearch (path)
open WhirFixedAssignment (Fixed compiled)
open WhirSharedMachine (shared)
noncomputable section

variable {X : Type} (p : Program X) (route : X → Request)

def program : Program (Option Fixed) :=
  OracleProgram.bind (rename prep p) fun x => rename escape (audit (route x))

def selected (w : World) := route (value p (domain prep w))

theorem decision (w : World) :
    value (program p route) w = value (audit (selected p route w)) (domain escape w) := by
  rw [program,result,(execution prep p w).1,(execution escape _ w).1]
  rfl

private theorem stable (r : Request) (w v : World) (h : path (audit r) w = path (audit r) v) :
    w ∈ event (audit r) incorrect ↔ v ∈ event (audit r) incorrect := by
  have e := congrArg (WhirLogSelection.chosen (audit r)) h
  rw [WhirLifetimeSearch.value,WhirLifetimeSearch.value] at e
  simp only [event,Set.mem_ofPred_eq,e]

private theorem wrong (r : Request) : law (event (audit r) incorrect) ≤ 1 / 2^81 := by
  unfold audit
  split
  · exact WhirHonestStreamSelection.installedOutput r.table r.advice.aux r.layout r.fields
  · exact WhirHonestStreamSelection.selectorOutput r.table r.advice.aux r.layout r.fields

theorem output : law (event (program p route) incorrect) ≤ 1 / 2^81 := by
  refine (measure_mono ?_).trans (adaptive p (fun x => audit (route x))
    (fun x => event (audit (route x)) incorrect) (fun x => stable (route x)) _ (fun x => wrong _))
  rintro w ⟨f,hit,no⟩
  change value (program p route) w = some f at hit
  rw [decision] at hit
  exact ⟨f,hit,no⟩

def certificate (f : Fixed) (w : World) :=
  let c := compiled f
  ∃ a t o, value (rename escape (WhirStatement.verifier c)) w = some (a,t,o) ∧ valid c a o

theorem statement :
    law {w | ∃ f, value (program p route) w = some f ∧ ¬ certificate f w} ≤ 1 / 2^78 := by
  refine (measure_mono ?_).trans (adaptive p (fun x => audit (route x))
    (fun x => bad (route x)) (fun x => determined (route x)) _ (fun x => risk _))
  rintro w ⟨f,hit,no⟩
  rw [decision] at hit
  by_contra safe
  obtain ⟨a,t,o,yes,ok⟩ := certified (selected p route w) f (domain escape w) hit safe
  exact no ⟨a,t,o,(execution escape _ w).1.trans yes,ok⟩

theorem compatible (w : World)
    (ok : ∀ x ∈ keys (path (audit (selected p route w)) w), ¬ reserved x) :
    (run (program p route) (shared w)).run =
      (run (WhirHonestStreamRouting.program (rename prep p) route) (shared w)).run := by
  unfold program WhirHonestStreamRouting.program
  rw [OracleProgram.run_bind,OracleProgram.run_bind,ObservationReplay.run_bind,
    ObservationReplay.run_bind]
  have eq : route (run (rename prep p) (shared w)).run.1 = selected p route w :=
    congrArg route (execution prep p w).1
  rw [eq,unchanged _ w ok]

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamSeparated
