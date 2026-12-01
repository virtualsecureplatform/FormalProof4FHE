module
import all FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit
import all FormalProof4FHETest.HasteBootsNativeGoldRadixProgramAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.Input' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.Input

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.Call' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.Call

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.Call.context' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.Call.context

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.prepare' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.prepare

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.Receipt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.Receipt

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.Progress' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.Progress

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.advance' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.advance

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.loop

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.Checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.Checked

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.advance_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.advance_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.loop_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.loop_trace

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.prepare_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.prepare_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.Trace.receipts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.Trace.receipts

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.Trace.indices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.Trace.indices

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.prepare
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.decomposition,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.publicSources,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.vector]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.loop
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.prepare,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.program,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.advance]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.advance
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.completion]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.Trace.receipts
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.advance_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.prepare_spec]

namespace NativeGoldPbsRadixLoopCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases
open NativeGoldRadixProgramCases
open NativeGoldPbsRadixLoop
private def input : NativeGoldPbsRadixLoop.Input := ⟨pp,setup,sources,⟨[proof,proof],by decide⟩,runtime⟩
example : (prepare input 0).map (fun call => (call.half,call.input.digits.val.length,call.input.source.parameters.queries.val)) = some (0,8,547) := by decide +kernel
example : (prepare input 1).map (fun call => (call.half,call.input.digits.val.length,call.input.source.parameters.queries.val)) = some (1,8,547) := by decide +kernel
example : (prepare input 2).isNone = true := by decide +kernel
example : (prepare {input with proofs := ⟨[proof],by decide⟩} 1).isNone = true := by decide +kernel
example : (OracleProgram.run (loop input single batch 0 0 ⟨parent,(),[]⟩) world).run.2 = [] := rfl
private def distinctRoots (count : NativeUsizeMessage.Usize) : NativePrefixCodec.Vector NativeRootMessage.Digest :=
  ⟨List.ofFn (fun i : Fin count.val => fun _ => ⟨i.val%256,Nat.mod_lt _ (by decide)⟩),by simpa only [List.length_ofFn] using count.isLt⟩
private def distinct : NativeGoldPbsRadixLoop.Input := {input with sources.coefficients := distinctRoots 17, sources.inputs := distinctRoots 2}
example : (prepare distinct 0).map (fun call => call.input.digits.val.map (fun source => (source.root 0).val)) = some (List.range 8) := by decide +kernel
example : (prepare distinct 1).map (fun call => call.input.digits.val.map (fun source => (source.root 0).val)) = some (List.range' 8 8) := by decide +kernel
example : (prepare distinct 1).map (fun call => (call.input.source.root 0).val) = some 1 := by decide +kernel
end NativeGoldPbsRadixLoopCases
