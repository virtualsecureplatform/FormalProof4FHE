module
import all FormalProof4FHE.HasteBoots.NativeLookupScalarFirstRead
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeLookupCheckedSeedAncestryAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupScalarFirstRead.AtFirst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupScalarFirstRead.AtFirst

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupScalarFirstRead.RegistryAtFirst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupScalarFirstRead.RegistryAtFirst

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupScalarFirstRead.protocol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupScalarFirstRead.protocol

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupScalarFirstRead.completed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupScalarFirstRead.completed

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
  requires ``FormalProof4FHE.HasteBoots.NativeLookupScalarFirstRead.AtFirst
    [``FormalProof4FHE.HasteBoots.ProgramFirstStreamRead.First,
     ``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.entries,
     ``FormalProof4FHE.HasteBoots.SourceHistoryOwnerLog.selected]
  requires ``FormalProof4FHE.HasteBoots.NativeLookupScalarFirstRead.RegistryAtFirst
    [``FormalProof4FHE.HasteBoots.NativeSharedLookupParent.contexts,
     ``FormalProof4FHE.HasteBoots.NativeBrakedownContext.context,
     ``FormalProof4FHE.HasteBoots.NativeLookupScalarFirstRead.AtFirst]
  requires ``FormalProof4FHE.HasteBoots.NativeLookupScalarFirstRead.protocol
    [``FormalProof4FHE.HasteBoots.NativeLookupCheckedSeedAncestry.protocol_in,
     ``FormalProof4FHE.HasteBoots.LookupExecutionOrigin.recover,
     ``FormalProof4FHE.HasteBoots.LookupScalarTrace.logged_of_success,
     ``FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.scalar_headers,
     ``FormalProof4FHE.HasteBoots.NativeSharedLookupExecution.bound_origin,
     ``FormalProof4FHE.HasteBoots.NativeSharedLookupChild.launch_spec,
     ``FormalProof4FHE.HasteBoots.NativeSharedLookupBody.body_bound,
     ``FormalProof4FHE.HasteBoots.LookupScalarTrace.origin_unique,
     ``FormalProof4FHE.HasteBoots.LookupScalarTrace.completed_in,
     ``FormalProof4FHE.HasteBoots.ProgramFirstStreamRead.of_output,
     ``FormalProof4FHE.HasteBoots.NativeChildSeedView.HasHeader.quote,
     ``FormalProof4FHE.HasteBoots.ProgramSeedSourceReadCut.owner]
  requires ``FormalProof4FHE.HasteBoots.NativeLookupScalarFirstRead.completed
    [``FormalProof4FHE.HasteBoots.NativeGoldLookupVerification.program_batches_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldLookupVerification.prepare_spec,
     ``FormalProof4FHE.HasteBoots.NativeRegisteredLookup.helpers_erasure,
     ``FormalProof4FHE.HasteBoots.NativeGoldHelperVerification.helpers_origin,
     ``FormalProof4FHE.HasteBoots.NativeSharedLookupHelpers.run_protocol,
     ``FormalProof4FHE.HasteBoots.NativeGoldLookupVerification.program_helpers,
     ``FormalProof4FHE.HasteBoots.NativeLookupScalarFirstRead.protocol]
  for name in [``FormalProof4FHE.HasteBoots.NativeLookupScalarFirstRead.AtFirst,``FormalProof4FHE.HasteBoots.NativeLookupScalarFirstRead.RegistryAtFirst,``FormalProof4FHE.HasteBoots.NativeLookupScalarFirstRead.protocol,``FormalProof4FHE.HasteBoots.NativeLookupScalarFirstRead.completed] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.ScalarProofFraming.roundDomain_of_bytes, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.of_bytes, `FormalProof4FHE.HasteBoots.NativePBS.evaluate, `FormalProof4FHE.HasteBoots.NativeKeySwitch.switch, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound] do
      unless counts.getD forbidden 0 = 0 do
        throwError "first-read source selection uses independent proof bytes, probability claims or obsolete arithmetic"

noncomputable section
namespace ScalarFirstReadCases
open FormalProof4FHE.HasteBoots
open HasteBootsSmoke.SharedBodyExecutionSmoke (description registry helper parent requests proof world completed accepted_bound)
open CheckedSeedAncestryCases (native framed small)
example : ∃ result, completed.1 = some (.bound result) ∧
    (NativeLookupScalarFirstRead.RegistryAtFirst native world description registry result ∨
      SeedQuoteOrder.Bad OracleProgramMachine.step native world) := by
  obtain ⟨result,success⟩ := accepted_bound
  exact ⟨result,success,NativeLookupScalarFirstRead.protocol (fun _ => 0) native description registry helper parent requests proof 30 30 30 world result
    success (List.Sublist.refl _) framed small (by change 1 ≤ 2^21; decide +kernel) (by change 1 ≤ 2^20; decide +kernel)⟩
private def outer := OracleProgram.Program.read [7] 999 1 (fun _ => native)
private theorem prepend_log {A : Type} (next : OracleProgram.Program A) (reference : InputIndexedOracle.World) :
    (OracleProgram.run next reference).run.2.Sublist (OracleProgram.run (.read [7] 999 1 (fun _ => next)) reference).run.2 := by
  change (OracleProgram.run next reference).run.2.Sublist
    ([NativeTranscript.Observation.output [7] 999 (InputIndexedOracle.bytes reference [7] 999 1)] ++ (OracleProgram.run next reference).run.2)
  exact List.sublist_append_right _ _
private theorem observed : (OracleProgram.run native world).run.2.Sublist (OracleProgram.run outer world).run.2 := by
  unfold outer
  exact prepend_log native world
example : ∃ result, completed.1 = some (.bound result) ∧
    (NativeLookupScalarFirstRead.RegistryAtFirst outer world description registry result ∨
      SeedQuoteOrder.Bad OracleProgramMachine.step outer world) := by
  obtain ⟨result,success⟩ := accepted_bound
  exact ⟨result,success,NativeLookupScalarFirstRead.protocol (fun _ => 0) outer description registry helper parent requests proof 30 30 30 world result
    success observed framed small (by change 1 ≤ 2^21; decide +kernel) (by change 1 ≤ 2^20; decide +kernel)⟩
end ScalarFirstReadCases

end
