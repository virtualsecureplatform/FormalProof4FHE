module
import all FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsSmoke

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.repetitions' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.repetitions

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.job_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.job_count

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.statement_small' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.statement_small

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.roots_fit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.roots_fit

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.domains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.domains

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.scalar_headers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.scalar_headers

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.scalar_framed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.scalar_framed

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
  requires ``FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.repetitions
    [``FormalProof4FHE.HasteBoots.NativeLookupRequestWire.Request.config,
     ``FormalProof4FHE.HasteBoots.NativeLookupRequestWire.Config.repetitions]
  requires ``FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.job_count
    [``FormalProof4FHE.HasteBoots.NativeSharedLookupPrelude.protocol_contract,
     ``FormalProof4FHE.HasteBoots.NativeSharedLookupProofShape.check_spec,
     ``FormalProof4FHE.HasteBoots.NativeSharedLookupPreflight.preflight_spec]
  requires ``FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.statement_small
    [``FormalProof4FHE.HasteBoots.NativeSharedLookupPrelude.protocol_contract,
     ``FormalProof4FHE.HasteBoots.NativeSharedLookupStatement.build_spec,
     ``FormalProof4FHE.HasteBoots.NativeSharedLookupPreflight.geometry_bounds,
     ``FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.job_count,
     ``FormalProof4FHE.HasteBoots.CheckedScalarStatementSize.infos_small,
     ``FormalProof4FHE.HasteBoots.NativeSharedLookupStatement.infos_numVariables]
  requires ``FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.roots_fit
    [``FormalProof4FHE.HasteBoots.NativeSharedLookupPrelude.protocol_contract,
     ``FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.job_count,
     ``FormalProof4FHE.HasteBoots.NativeRootMessage.encode_length,
     ``FormalProof4FHE.HasteBoots.NativeUsizeMessage.encode_length]
  requires ``FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.domains
    [``FormalProof4FHE.HasteBoots.NativeSharedLookupBody.finished_preflight,
     ``FormalProof4FHE.HasteBoots.NativeScalarBatchPreflight.beginVerify_ok_iff,
     ``FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.statement_small,
     ``FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.roots_fit,
     ``FormalProof4FHE.HasteBoots.NativeScalarCheckedFrameBounds.statement_size,
     ``FormalProof4FHE.HasteBoots.NativeScalarCheckedFrameBounds.round_domain]
  requires ``FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.scalar_headers
    [``FormalProof4FHE.HasteBoots.NativeLookupTranscriptExtension.ready_extends,
     ``FormalProof4FHE.HasteBoots.NativeForkAncestry.start_header,
     ``FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.roots_fit,
     ``FormalProof4FHE.HasteBoots.NativeScalarCheckedFrameBounds.verify,
     ``FormalProof4FHE.HasteBoots.NativeTranscriptExtension.Extends.header]
  requires ``FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.scalar_framed
    [``FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.scalar_headers]
  for name in [``FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.repetitions,``FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.job_count,``FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.statement_small,``FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.roots_fit,``FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.domains,``FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.scalar_headers,``FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.scalar_framed] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.ScalarProofFraming.roundDomain_of_bytes, `FormalProof4FHE.HasteBoots.ScalarProofFraming.bounded_source_iff, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.of_bytes, `FormalProof4FHE.HasteBoots.NativePBS.evaluate, `FormalProof4FHE.HasteBoots.NativeKeySwitch.switch, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound] do
      unless counts.getD forbidden 0 = 0 do
        throwError "checked child framing uses an independent proof-byte source, probability claim or obsolete arithmetic"
  for name in [``FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.repetitions,``FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.job_count,``FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.statement_small,``FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.roots_fit,``FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.domains,``FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.scalar_headers,``FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.scalar_framed] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.NativeScalarTranscriptExtension.RoundDomain, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.Domain, `FormalProof4FHE.HasteBoots.NativeLookupBodyFraming.Domain, `FormalProof4FHE.HasteBoots.NativeChildParentFraming.PacketDomain, `FormalProof4FHE.HasteBoots.NativeTranscriptFraming.Framed, `FormalProof4FHE.HasteBoots.NativeTranscriptExtension.Extends] do
            unless counts.getD forbidden 0 = 0 do
              throwError "checked child framing assumes an independent byte or framing certificate"

noncomputable section
namespace LookupScalarCheckedFrameCases
open FormalProof4FHE.HasteBoots
open HasteBootsSmoke.SharedBodyExecutionSmoke (description registry helper parent requests proof world completed accepted_bound)
example : ∃ result, completed.1 = some (.bound result) ∧
    ∃ origin : LookupExecutionOrigin.Origin description registry helper parent requests proof 30 30 30 world result,
      origin.ready.jobs.length = 1 ∧
        (NativeScalarBatchWire.statementCodec.encode origin.ready.statement).length < TranscriptFrame.lengthLimit ∧
        NativeScalarTranscriptExtension.RoundDomain proof.algebra := by
  obtain ⟨result,success⟩ := accepted_bound
  let origin := Classical.choice (LookupExecutionOrigin.recover description registry helper parent requests proof 30 30 30 world result success)
  have domains := NativeLookupScalarCheckedFrames.domains origin (by change 1 ≤ 2^20; decide +kernel)
  refine ⟨result,success,origin,?_,domains.2⟩
  rw [NativeLookupScalarCheckedFrames.job_count origin]
  rfl
end LookupScalarCheckedFrameCases

end
