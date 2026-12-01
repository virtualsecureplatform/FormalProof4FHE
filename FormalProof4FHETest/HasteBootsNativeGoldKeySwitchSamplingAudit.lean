module
import all FormalProof4FHE.HasteBoots.NativeGoldKeySwitchSampling
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchSampling.request' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchSampling.request

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchSampling.compress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchSampling.compress

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchSampling.resumeCompression' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchSampling.resumeCompression

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchSampling.compress_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchSampling.compress_trace

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchSampling.Trace.completed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchSampling.Trace.completed

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchSampling.Trace.requests' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchSampling.Trace.requests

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchSampling.compress
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchSampling.request,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.sample,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.step]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchSampling.resumeCompression
    [``FormalProof4FHE.HasteBoots.NativeFieldVector.drive,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.step,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchSampling.compress]

namespace NativeGoldKeySwitchSamplingCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases
open NativeGoldKeySwitchSampling
example : (request 4 parent).label = NativeTranscript.utf8 "canonical key-switch public input challenges" := rfl
example : (OracleProgram.run (compress 4 0 9 ⟨parent,[]⟩) world).run.2.length = 1 := by decide +kernel
example : (match (OracleProgram.run (compress 4 0 9 ⟨parent,[]⟩) world).run.1 with
    | .suspended progress request state remaining => (progress.entries.length,request.count.val,state.values.length,remaining)
    | _ => (99,99,99,99)) = (0,4,0,8) := by decide +kernel
example : (match (OracleProgram.run (compress 4 0 9 ⟨parent,[]⟩) world).run.1 with
    | .suspended progress request state remaining =>
        (OracleProgram.run (resumeCompression 4 0 0 remaining progress request state) world).run.2.length
    | _ => 99) = 0 := by decide +kernel
end NativeGoldKeySwitchSamplingCases
