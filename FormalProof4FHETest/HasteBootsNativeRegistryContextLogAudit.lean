module
import all FormalProof4FHE.HasteBoots.NativeRegistryContextLog
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsSmoke

/-- info: 'FormalProof4FHE.HasteBoots.NativeRegistryContextLog.register' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeRegistryContextLog.register

/-- info: 'FormalProof4FHE.HasteBoots.NativeRegistryContextLog.prepare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeRegistryContextLog.prepare

/-- info: 'FormalProof4FHE.HasteBoots.NativeRegistryContextLog.protocol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeRegistryContextLog.protocol

/-- info: 'FormalProof4FHE.HasteBoots.NativeRegistryContextLog.source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeRegistryContextLog.source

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
  requires ``FormalProof4FHE.HasteBoots.NativeRegistryContextLog.register
    [``FormalProof4FHE.HasteBoots.NativeSharedLookupParent.register,``FormalProof4FHE.HasteBoots.NativeSharedLookupParent.contexts]
  requires ``FormalProof4FHE.HasteBoots.NativeRegistryContextLog.prepare
    [``FormalProof4FHE.HasteBoots.NativeSharedLookupParent.prepare,``FormalProof4FHE.HasteBoots.NativeRegistryContextLog.register]
  requires ``FormalProof4FHE.HasteBoots.NativeRegistryContextLog.protocol
    [``FormalProof4FHE.HasteBoots.NativeSharedLookupExecution.bound_origin,``FormalProof4FHE.HasteBoots.NativeSharedLookupParent.begin_spec,``FormalProof4FHE.HasteBoots.NativeSharedLookupParent.begin,``FormalProof4FHE.HasteBoots.NativeSharedLookupExecution.run_protocol,``FormalProof4FHE.HasteBoots.NativeRegistryContextLog.prepare]
  requires ``FormalProof4FHE.HasteBoots.NativeRegistryContextLog.source
    [``FormalProof4FHE.HasteBoots.NativeRegistryAncestry.bound_registration,``FormalProof4FHE.HasteBoots.SelectedSourceContext.contexts_log,``FormalProof4FHE.HasteBoots.NativeRegistryContextLog.protocol]
  for name in [``FormalProof4FHE.HasteBoots.NativeRegistryContextLog.protocol,``FormalProof4FHE.HasteBoots.NativeRegistryContextLog.source] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.LookupExecutionOrigin.Origin, `FormalProof4FHE.HasteBoots.NativeTranscriptFraming.Framed, `FormalProof4FHE.HasteBoots.NativeSeedAncestry.Realized, `FormalProof4FHE.HasteBoots.NativeLookupScalarFirstRead.RegistryAtFirst] do
            unless counts.getD forbidden 0 = 0 do
              throwError "native registry log containment assumes an independent source or framing certificate"
          unless ← isProp (← argument.fvarId!.getDecl).type do
            for forbidden in [`FormalProof4FHE.HasteBoots.NativeTranscript.Observation, `MerkleTreeExtractor.QueryLog] do
              unless counts.getD forbidden 0 = 0 do
                throwError "native registry log containment assumes an independent history"

noncomputable section
namespace RegistryContextLogCases
open FormalProof4FHE.HasteBoots
open HasteBootsSmoke.SharedBodyExecutionSmoke (description registry helper parent requests proof world completed accepted_bound)
example : (OracleProgram.run (NativeSharedLookupParent.contexts description registry.val) world).run.2.Sublist completed.2 := by
  obtain ⟨result,success⟩ := accepted_bound
  exact NativeRegistryContextLog.protocol description registry helper parent requests proof 30 30 30 world result success
example : (OracleProgram.run (NativeBrakedownContext.context description (registry.val.get ⟨0,by change 0 < 1; decide⟩).parameters) world).run.2.Sublist completed.2 := by
  obtain ⟨result,success⟩ := accepted_bound
  exact NativeRegistryContextLog.source description registry helper parent requests proof 30 30 30 world result success _ (List.get_mem _ _)
end RegistryContextLogCases
end
