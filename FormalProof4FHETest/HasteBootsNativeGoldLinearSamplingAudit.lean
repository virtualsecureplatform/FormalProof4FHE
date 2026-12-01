module
import all FormalProof4FHE.HasteBoots.NativeGoldLinearSampling
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearSampling.request' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearSampling.request

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearSampling.compress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearSampling.compress

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearSampling.resumeCompression' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearSampling.resumeCompression

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearSampling.compress_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearSampling.compress_trace

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearSampling.Trace.completed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearSampling.Trace.completed

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearSampling.Trace.requests' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearSampling.Trace.requests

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearSampling.compress
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearSampling.request,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.sample,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.step]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearSampling.resumeCompression
    [``FormalProof4FHE.HasteBoots.NativeFieldVector.drive,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.step,
     ``FormalProof4FHE.HasteBoots.NativeGoldLinearSampling.compress]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearSampling.Trace.completed
    [``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.step_spec]

namespace NativeGoldLinearSamplingCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases
open NativeGoldLinearSampling
private def before : NativeGoldNttRelationSampling.Compression := ⟨parent,[]⟩
private def summary (result : NativeGoldNttRelationSampling.Result) : Nat × Nat × Nat := match result with
  | .suspended progress request _ remaining => (progress.entries.length,request.count.val,remaining)
  | _ => (99,99,99)
example : summary (OracleProgram.run (compress 4 0 19 before) world).run.1 = (0,4,18) := by decide +kernel
example : (request 4 parent).label = NativeTranscript.utf8 "packed linear independent challenges" := rfl
example : (OracleProgram.run (compress 4 0 19 before) world).run.2.length = 1 := by decide +kernel
example : (OracleProgram.run (compress 4 0 0 before) world).run.1 = .done before := rfl
end NativeGoldLinearSamplingCases
