module
import all FormalProof4FHE.HasteBoots.NativeGoldPbsValidation
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.checked' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.checked

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.power' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.power

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.padded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.padded

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.dimensions' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.dimensions

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.decomposition' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.decomposition

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.checkTasks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.checkTasks

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.sourceTasks' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.sourceTasks

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.helperTask' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.helperTask

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.canonicalSetup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.canonicalSetup

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.allowances' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.allowances

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.budget' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.budget

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.validate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.validate

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.checked_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.checked_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.decomposition_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.decomposition_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.checkTasks_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.checkTasks_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.replay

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.validate
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.dimensions,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.sourceTasks,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.checkTasks,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.helperTask,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.decomposition,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.canonicalSetup,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.budget]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.canonicalSetup
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.publicKey,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.checkTasks]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.allowances
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.dimensions,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.checked]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.decomposition
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.count,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.checked,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.padded]

namespace NativeGoldPbsEntryValidationCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases
open NativeGoldPbsValidation
example : (dimensions cfg 4).map (fun dimensions => List.ofFn (fun index => (dimensions index).val)) = some [19,21,9,11] := by decide +kernel
example : (dimensions cfg 3).isNone = true := by decide +kernel
example : (decomposition cfg).map (fun pair => (pair.1.val,pair.2.val)) = some (2097152,8) := by decide +kernel
example : budget cfg 4 = true := by decide +kernel
example : (allowances cfg 4).map (fun allowances => List.ofFn (fun index => (allowances index).val)) =
    some [6,5,1,2,3,2,17,5,3,2,5,6,5,1,2,3,2] := by decide +kernel
example : (OracleProgram.run (validate pp setup) world).run.1 = true := by decide +kernel
example : (OracleProgram.run (validate pp setup) world).run.2.length = 22 := by decide +kernel
private def badMonomial := Function.update pp 10 {pp 10 with numVariables := 18}
example : (OracleProgram.run (validate badMonomial setup) world).run.1 = false := by decide +kernel
example : (OracleProgram.run (validate badMonomial setup) world).run.2.length = 5 := by decide +kernel
private def badHelper := Function.update pp 16 {pp 16 with width := 2}
example : (OracleProgram.run (validate badHelper setup) world).run.2.length = 11 := by decide +kernel
private def badFinalKey := Function.update pp 13 {pp 13 with width := 8}
example : (OracleProgram.run (validate badFinalKey setup) world).run.1 = false := by decide +kernel
example : (OracleProgram.run (validate badFinalKey setup) world).run.2.length = 18 := by decide +kernel
example : (OracleProgram.run (validate pp {setup with br.roots := roots 15}) world).run.2.length = 12 := by decide +kernel
example : (OracleProgram.run (validate pp {setup with br.context := fun _ => 1}) world).run.2.length = 21 := by decide +kernel
example : (OracleProgram.run (validate pp {setup with ks.context := fun _ => 1}) world).run.2.length = 22 := by decide +kernel
end NativeGoldPbsEntryValidationCases
