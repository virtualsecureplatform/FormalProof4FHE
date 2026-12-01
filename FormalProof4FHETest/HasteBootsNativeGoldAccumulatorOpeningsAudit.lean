module
import all FormalProof4FHE.HasteBoots.NativeGoldAccumulatorOpenings
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorOpenings.loop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorOpenings.loop

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorOpenings.loop_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorOpenings.loop_trace

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorOpenings.Trace.calls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorOpenings.Trace.calls

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorOpenings.Trace.receipts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorOpenings.Trace.receipts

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorOpenings.loop
    [``FormalProof4FHE.HasteBoots.NativeGoldBatchPcsProgram.program,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.advance]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorOpenings.Trace.calls
    [``FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.advance_spec]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorOpenings.Trace.receipts
    [``FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.advance_spec]

namespace NativeGoldAccumulatorOpeningCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases
open NativeGoldNttRelationOpenings (Progress)
private def choose : NativeGoldBatchPcsProgram.Scheduler Unit := fun _ _ memory => .pure (none,memory)
private def before : Progress Unit := ⟨parent,(),[]⟩
example : (OracleProgram.run (NativeGoldAccumulatorOpenings.loop ⟨fun _ => false,fun _ => false,fun _ => none⟩ 0 choose 0 [] before) world).run.1 = .done before := rfl
example : (OracleProgram.run (NativeGoldAccumulatorOpenings.loop ⟨fun _ => false,fun _ => false,fun _ => none⟩ 0 choose 0 [] before) world).run.2 = [] := rfl
end NativeGoldAccumulatorOpeningCases
