module
import all FormalProof4FHE.HasteBoots.NativeGoldPcsCheckedFrames
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsCausalPcsSmoke

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPcsCheckedFrames.prepared_checks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPcsCheckedFrames.prepared_checks

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPcsCheckedFrames.response_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPcsCheckedFrames.response_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPcsCheckedFrames.prepared_domain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPcsCheckedFrames.prepared_domain

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPcsCheckedFrames.prepared_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPcsCheckedFrames.prepared_extension

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPcsCheckedFrames.accepted_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPcsCheckedFrames.accepted_extension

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPcsCheckedFrames.prepared_checks
    [``FormalProof4FHE.HasteBoots.NativeGoldPcsWorkers.prepared_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldPcsEncoding.encoded_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldPcsColumns.columns_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldPcsPrelude.sampling_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldPcsBinding.bound_check]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPcsCheckedFrames.response_length
    [``FormalProof4FHE.HasteBoots.NativeBrakedownParameters.computed_sizes,
     ``FormalProof4FHE.HasteBoots.NativeGoldPcsOpening.check_iff,
     ``FormalProof4FHE.HasteBoots.CheckedPcsMetadataSize.row_length]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPcsCheckedFrames.prepared_domain
    [``FormalProof4FHE.HasteBoots.NativeGoldPcsCheckedFrames.prepared_checks,
     ``FormalProof4FHE.HasteBoots.NativeGoldPcsCheckedFrames.response_length,
     ``FormalProof4FHE.HasteBoots.CheckedPcsMetadataSize.opening_length,
     ``FormalProof4FHE.HasteBoots.NativeBrakedownParameters.build_spec]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPcsCheckedFrames.prepared_extension
    [``FormalProof4FHE.HasteBoots.NativeGoldPcsCheckedFrames.prepared_domain,
     ``FormalProof4FHE.HasteBoots.NativeGoldPcsTranscriptExtension.prepared]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPcsCheckedFrames.accepted_extension
    [``FormalProof4FHE.HasteBoots.NativeGoldPcsProgram.completed_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldPcsCheckedFrames.prepared_domain,
     ``FormalProof4FHE.HasteBoots.NativeGoldPcsTranscriptExtension.accepted]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldPcsCheckedFrames.prepared_checks,``FormalProof4FHE.HasteBoots.NativeGoldPcsCheckedFrames.prepared_domain,``FormalProof4FHE.HasteBoots.NativeGoldPcsCheckedFrames.prepared_extension,``FormalProof4FHE.HasteBoots.NativeGoldPcsCheckedFrames.accepted_extension] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.NativeGoldPcsTranscriptExtension.Domain, `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.Domain,
              `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.CallFits, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.Domain] do
            unless counts.getD forbidden 0 = 0 do
              throwError "checked helper framing assumes a serialized-proof domain"
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldPcsCheckedFrames.prepared_checks,``FormalProof4FHE.HasteBoots.NativeGoldPcsCheckedFrames.response_length,``FormalProof4FHE.HasteBoots.NativeGoldPcsCheckedFrames.prepared_domain,``FormalProof4FHE.HasteBoots.NativeGoldPcsCheckedFrames.prepared_extension,``FormalProof4FHE.HasteBoots.NativeGoldPcsCheckedFrames.accepted_extension] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound,
        `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.trace_extension, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.of_bytes,
        `FormalProof4FHE.HasteBoots.NativePBS.evaluate, `FormalProof4FHE.HasteBoots.NativeKeySwitch.switch] do
      unless counts.getD forbidden 0 = 0 do
        throwError "checked native framing uses an independent proof-size domain, probability theorem or obsolete arithmetic"

noncomputable section
namespace NativeGoldPcsCheckedFramesCases
open FormalProof4FHE.HasteBoots
open NativePcsClaimSmoke (blockTables retainedParameters parent)
private def ctx : NativeGoldPcsExecution.Context :=
  ⟨blockTables,retainedParameters,parent,NativePcsClaimSmoke.Canonical.root,
    NativePcsClaimSmoke.Canonical.query.get (by decide +kernel),NativePcsClaimSmoke.Canonical.claimed,
    NativePcsClaimSmoke.Canonical.opening.get (by decide +kernel),18⟩
private def result := (OracleProgram.run ctx.prefix NativePcsClaimSmoke.Canonical.world).run.1
private def selected : NativeGoldPcsWorkers.Outcome → Option NativeGoldPcsWorkers.Prepared
  | .prepared work => some work
  | _ => none
private theorem present : (selected result).isSome = true := by decide +kernel
private def work := (selected result).get present
private theorem selected_spec (outcome : NativeGoldPcsWorkers.Outcome) (work : NativeGoldPcsWorkers.Prepared)
    (computed : selected outcome = some work) : outcome = .prepared work := by
  cases outcome with
  | «prefix» prior => cases computed
  | pairingUnavailable => cases computed
  | prepared original => cases Option.some.inj computed; rfl
private theorem computed : (OracleProgram.run ctx.prefix NativePcsClaimSmoke.Canonical.world).run.1 = .prepared work :=
  selected_spec result work (Option.some_get present).symm
example : ctx.opening.test.val.length = 6 ∧ ctx.opening.evaluation.val.length = 6 := by decide +kernel
example : NativeGoldPcsTranscriptExtension.Domain ctx :=
  NativeGoldPcsCheckedFrames.prepared_domain ctx NativePcsClaimSmoke.Canonical.world work computed (by decide +kernel) (by decide +kernel)
example : NativeTranscriptExtension.Extends ctx.transcript work.transcript :=
  NativeGoldPcsCheckedFrames.prepared_extension ctx NativePcsClaimSmoke.Canonical.world work computed (by decide +kernel) (by decide +kernel)
example : work.geometry.responseWords = 6 ∧ work.geometry.columns = 2 := by decide +kernel
end NativeGoldPcsCheckedFramesCases
end
