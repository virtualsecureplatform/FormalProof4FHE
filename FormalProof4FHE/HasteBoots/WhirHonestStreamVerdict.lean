module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamPrelude
import all FormalProof4FHE.HasteBoots.WhirHonestStreamInstalledGate

@[expose] public section
/-! The real checked audit log determines the full statement at the returned assignment. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamVerdict
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program run)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestAdaptivePlan (value result)
open WhirHonestSelectedVerifier (audit check)
open WhirHonestStreamDesign (Request)
open WhirLifetimeSearch (path)
open WhirSharedMachine (shared)
open WhirLookupRegistration (monitor monitored)
open WhirHonestGateTable (inputs)
open WhirHonestQueryInputs (fixed plans space)
open WhirHonestWideSelection (installed selector)
open WhirStatement (violation verifier holds)
open scoped Classical
noncomputable section

def loss (p : Program (Option Fixed)) : Set World :=
  {w | ∃ f, value p w = some f ∧ w ∈ violation (compiled f)}

variable (p : Program Fixed)

private def inspect (f : Fixed) := monitor (verifier (compiled f)) fun _ v =>
  decide (∃ a t o, v = some (a,t,o) ∧ ¬ holds (compiled f) a o)

private theorem tested (f : Fixed) (w : World) :
    value (inspect f) w = true ↔ w ∈ violation (compiled f) := by
  unfold inspect value
  rw [monitored]
  exact decide_eq_true_iff

private theorem hit (f : Fixed) (w : World) :
    (∃ g, value (check f) w = some g ∧ w ∈ violation (compiled g)) ↔
      w ∈ violation (compiled f) := by
  unfold check value
  rw [monitored]
  dsimp only
  cases eq : (run (verifier (compiled f)) (shared w)).run.1 with
  | none =>
    constructor
    · rintro ⟨_,h,_⟩
      cases h
    · rintro ⟨a,t,o,h,_⟩
      rw [eq] at h
      cases h
  | some v => simp

theorem selected (w : World) :
    w ∈ loss (audit p) ↔ w ∈ violation (compiled (value p w)) := by
  simp only [loss,Set.mem_ofPred_eq,audit,result]
  exact hit _ _

private theorem samePath (w : World) :
    path (OracleProgram.bind p inspect) w = path (audit p) w := by
  unfold path audit
  rw [OracleProgram.run_bind,OracleProgram.run_bind,ObservationReplay.run_bind,
    ObservationReplay.run_bind]
  simp only [inspect,check,monitored]

private theorem stable (w v : World) (eq : path (audit p) w = path (audit p) v) :
    w ∈ loss (audit p) ↔ v ∈ loss (audit p) := by
  rw [← samePath,← samePath] at eq
  have e := congrArg (WhirLogSelection.chosen (OracleProgram.bind p inspect)) eq
  rw [WhirLifetimeSearch.value,WhirLifetimeSearch.value] at e
  change value (OracleProgram.bind p inspect) w = value (OracleProgram.bind p inspect) v at e
  rw [result,result] at e
  rw [selected,selected,← tested,← tested,e]

private theorem estimate (h : law {w | w ∈ violation (compiled (value p w))} ≤ 1 / 2^78) :
    law (loss (audit p)) ≤ 1 / 2^78 := by
  exact (measure_mono (fun w => (selected p w).mp)).trans h

variable (r : Request)

def bad := loss (WhirHonestStreamDesign.audit r)

theorem determined (w v : World) (eq : path (WhirHonestStreamDesign.audit r) w =
    path (WhirHonestStreamDesign.audit r) v) : w ∈ bad r ↔ v ∈ bad r := by
  revert eq
  unfold bad WhirHonestStreamDesign.audit installed selector WhirHonestGateVerifier.guard
  split <;> split
  · exact stable _ w v
  · simp [loss,value,run]
  · exact stable _ w v
  · simp [loss,value,run]

theorem risk : law (bad r) ≤ 1 / 2^78 := by
  unfold bad WhirHonestStreamDesign.audit installed selector WhirHonestGateVerifier.guard
  split <;> split
  · rename_i h
    let i := inputs r.table h
    exact estimate _ (WhirHonestStreamInstalledLaw.audit (fixed i) (plans i)
      (space i) r.advice.aux r.layout r.fields)
  · simp [loss,value,run]
  · rename_i h
    let i := inputs r.table h
    exact estimate _ (WhirHonestStreamSemantic.statement (fixed i) (plans i)
      (space i) r.advice.aux r.layout r.fields)
  · simp [loss,value,run]

private theorem accepted (f : Fixed) (w : World) (ok : value (audit p) w = some f) :
    value (verifier (compiled f)) w ≠ none := by
  obtain ⟨eq,hit⟩ := WhirHonestStreamInstalledGate.accepted p w f ok
  rwa [eq]

theorem returned (f : Fixed) (w : World)
    (ok : value (WhirHonestStreamDesign.audit r) w = some f) :
    value (verifier (compiled f)) w ≠ none := by
  unfold WhirHonestStreamDesign.audit installed selector WhirHonestGateVerifier.guard at ok
  split at ok <;> split at ok
  · exact accepted _ f w ok
  · cases ok
  · exact accepted _ f w ok
  · cases ok

theorem certified (f : Fixed) (w : World)
    (ok : value (WhirHonestStreamDesign.audit r) w = some f) (safe : w ∉ bad r) :
    WhirHonestStreamSemantic.certified (compiled f) w := by
  obtain ⟨⟨a,t,o⟩,hit⟩ := Option.ne_none_iff_exists'.mp (returned r f w ok)
  refine ⟨a,t,o,hit,WhirHonestStreamTruth.universal _ _ _ ?_⟩
  exact Classical.byContradiction fun no => safe ⟨f,ok,a,t,o,hit,no⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamVerdict
