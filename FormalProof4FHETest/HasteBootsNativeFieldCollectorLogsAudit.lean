module
import all FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs.Source' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs.Source

/-- info: 'FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs.mono

/-- info: 'FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs.initial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs.initial

/-- info: 'FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs.collect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs.collect

/-- info: 'FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs.drive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs.drive

/-- info: 'FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs.values' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs.values

/-- info: 'FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs.first

open Lean Elab Command Meta

private partial def constants (expression : Expr) (counts : Std.HashMap Name Nat := {}) : Std.HashMap Name Nat :=
  match expression with
  | .const name _ => counts.insert name (counts.getD name 0 + 1)
  | .app fn arg => constants arg (constants fn counts)
  | .lam _ type body _ | .forallE _ type body _ => constants body (constants type counts)
  | .letE _ type value body _ => constants body (constants value (constants type counts))
  | .mdata _ body | .proj _ _ body => constants body counts
  | _ => counts

private def body (name : Name) : CommandElabM Expr := do
  match ← getConstInfo name with
  | .defnInfo info => pure info.value
  | .thmInfo info => pure info.value
  | _ => throwError "native packed declaration has no inspectable body"

private def requires (name : Name) (dependencies : List Name) : CommandElabM Unit := do
  let scope := name.getPrefix
  let mut counts := constants (← body name)
  let mut pending := counts.toList.map Prod.fst
  let mut visited : List Name := [name]
  while !pending.isEmpty do
    let some helper := pending.head? | break
    pending := pending.tail!
    if (scope.isPrefixOf helper || helper.toString.contains (scope.toString ++ ".")) && !visited.contains helper then
      visited := helper :: visited
      let declaration ← getConstInfo helper
      let value := match declaration with
        | .defnInfo info => some info.value
        | .thmInfo info => some info.value
        | _ => none
      if let some expression := value then
        let added := constants expression
        for (dependency, count) in added.toList do
          counts := counts.insert dependency (counts.getD dependency 0 + count)
          pending := dependency :: pending
  for dependency in dependencies do
    unless counts.getD dependency 0 > 0 do
      throwError "{name} must derive its result through {dependency}"


run_cmd do
  requires ``FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs.Source
    [``FormalProof4FHE.HasteBoots.NativeFieldVector.execute,
     ``FormalProof4FHE.HasteBoots.NativeFieldVector.initial]
  requires ``FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs.collect
    [``FormalProof4FHE.HasteBoots.NativeFieldVector.execute_add]
  requires ``FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs.drive
    [``FormalProof4FHE.HasteBoots.NativeFieldVector.finish_state,
     ``FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs.collect,
     ``FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs.mono]
  requires ``FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs.values
    [``FormalProof4FHE.HasteBoots.NativeFieldVectorLaw.values,
     ``FormalProof4FHE.HasteBoots.NativeFieldVectorValues.project]
  requires ``FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs.first
    [``FormalProof4FHE.HasteBoots.NativePrimeReadExposure.collect_read,
     ``FormalProof4FHE.HasteBoots.ProgramFirstStreamRead.of_output,
     ``FormalProof4FHE.HasteBoots.CanonicalByteSampler.byteCount_positive]
  for name in [``FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs.Source,``FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs.collect,``FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs.drive,``FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs.values,``FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs.first] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.native_soundness_bound,
        `FormalProof4FHE.HasteBoots.PackedSumcheckProbability.all_agree_bound, `FormalProof4FHE.HasteBoots.GoldEqualityPointLaw.assemble] do
      unless counts.getD forbidden 0 = 0 do
        throwError "native base-field endpoint uses unrelated uniform-coin soundness or extension-field assembly"

namespace NativeFieldCollectorLogsCases
open FormalProof4FHE.HasteBoots
open NativeFieldCollectorLogs
private def phase : NativeTranscript.FieldPhase := ⟨⟨[],fun _ => 0⟩,[],[]⟩
private def world : InputIndexedOracle.World
  | .inl (_,offset) => if offset = 0 then 31 else if offset = 1 then 2 else 3
  | .inr _ => 0
private def collected (fuel : ℕ) := NativeFieldVector.execute 17 fuel (NativeFieldVector.initial phase 2) world
-- Candidate 31 is rejected; resumption retains its byte and original cursor.
example : (collected 1).1.values = [] ∧ (collected 1).1.remaining = 2 ∧
    (collected 1).1.phase.consumed.length = 1 := by decide +kernel
example : (collected 2).1.values = [2] ∧ (collected 2).1.remaining = 1 := by decide +kernel
example : (collected 3).1.values = [2,3] ∧ (collected 3).1.remaining = 0 ∧
    (collected 3).1.phase.consumed.length = 3 := by decide +kernel
example : (collected 1).2.length = 1 ∧ (collected 3).2.length = 3 := by decide +kernel
example : (NativeFieldVector.execute 17 2 (collected 1).1 world).1.values = [2,3] := by decide +kernel
example : Source 17 phase 2 (collected 3).1 world (collected 3).2 :=
  ⟨3,rfl,List.Sublist.refl _⟩
example : ∃ budget, NativeFieldVectorLaw.values 17 budget 2 phase world =
    some (fun index => (((collected 3).1.values[index.val]?.getD 0 : ℕ) : ZMod 17)) :=
  values (⟨3,rfl,List.Sublist.refl _⟩ : Source 17 phase 2 (collected 3).1 world (collected 3).2) (by decide +kernel)
private def prequery : OracleProgram.Program NativeFieldVector.State :=
  .read phase.pending.input 99 1 (fun _ => NativeFieldVector.collect 17 3 (NativeFieldVector.initial phase 2))
private theorem prequery_source : Source 17 phase 2 (collected 3).1 world (OracleProgram.run prequery world).run.2 := by
  refine ⟨3,rfl,?_⟩
  simp only [prequery,OracleProgram.run,ObservationReplay.run_bind,NativeFieldVector.run_collect]
  exact List.sublist_append_right _ _
private def knownFirst : ProgramFirstStreamRead.First prequery world phase.pending.input :=
  ⟨0,99,1,(fun _ => NativeFieldVector.collect 17 3 (NativeFieldVector.initial phase 2)),rfl,rfl,rfl,by decide,rfl⟩
-- The original native draw recovers the earlier read, even at offset 99.
example : ∃ first : ProgramFirstStreamRead.First prequery world phase.pending.input, first.position = 0 := by
  obtain ⟨first⟩ := NativeFieldCollectorLogs.first prequery prequery_source (by decide +kernel) (by decide) (by decide)
  exact ⟨first,first.position_unique knownFirst⟩
private def emptyPrequery : OracleProgram.Program NativeFieldVector.State :=
  .read phase.pending.input 0 0 (fun _ => prequery)
private def afterEmpty : ProgramFirstStreamRead.First emptyPrequery world phase.pending.input :=
  ⟨1,99,1,(fun _ => NativeFieldVector.collect 17 3 (NativeFieldVector.initial phase 2)),rfl,rfl,rfl,by decide,rfl⟩
example : afterEmpty.position = 1 ∧ afterEmpty.offset = 99 := ⟨rfl,rfl⟩
example : CausalStreamExposure.firstRead OracleProgramMachine.step
    (OracleProgram.runPrefix afterEmpty.position emptyPrequery world).run = some phase.pending.input := afterEmpty.selected
end NativeFieldCollectorLogsCases
