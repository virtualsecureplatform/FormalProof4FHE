module
import all FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit
import all FormalProof4FHETest.HasteBootsNativeGoldNttRelationWireAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.Item' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.Item

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.Call' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.Call

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.Call.context' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.Call.context

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.Receipt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.Receipt

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.Progress' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.Progress

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.advance' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.advance

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.loop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.loop

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.Checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.Checked

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.advance_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.advance_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.loop_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.loop_trace

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.Trace.receipts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.Trace.receipts

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.Trace.done_calls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.Trace.done_calls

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.loop
    [``FormalProof4FHE.HasteBoots.NativeGoldBatchPcsProgram.program,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.advance]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.Trace.receipts
    [``FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.advance_spec]

namespace NativeGoldNttOpeningCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases
open NativeGoldNttCases
open NativeGoldNttRelationOpenings
private def choose : NativeGoldBatchPcsProgram.Scheduler Unit := fun _ _ memory => .pure (none,memory)
private def before : Progress Unit := ⟨parent,(),[]⟩
private def queries : NativePrefixCodec.Vector NativeGoldPcsWire.Query := ⟨[],by decide⟩
example : (OracleProgram.run (loop tables queries 0 choose 0 0 [] before) world).run.1 = .done before := rfl
example : (OracleProgram.run (loop tables queries 0 choose 0 0 [] before) world).run.2 = [] := rfl
end NativeGoldNttOpeningCases
