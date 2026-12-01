module
import all FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupChildFrames
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupChildFrames.initialized_blind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupChildFrames.initialized_blind

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupChildFrames.initialized_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupChildFrames.initialized_key

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupChildFrames.initialized_standard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupChildFrames.initialized_standard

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
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupChildFrames.initialized_blind
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.program_origin,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.program_origin,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.program_origin,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.loop_trace,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.Trace.receipts,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.prepare_spec,
     ``FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds.stage_width,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixChildFrames.completed]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupChildFrames.initialized_key
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.radixContext_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchLookupFrames.original_config,
     ``FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds.stage_width,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixChildFrames.completed]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupChildFrames.initialized_standard
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry.initialized_full,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry.original,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupChildFrames.initialized_blind,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupChildFrames.initialized_key]
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupChildFrames.initialized_blind,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupChildFrames.initialized_key,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupChildFrames.initialized_standard] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.ScalarProofFraming.roundDomain_of_bytes, `FormalProof4FHE.HasteBoots.ScalarProofFraming.bounded_source_iff, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.of_bytes, `FormalProof4FHE.HasteBoots.NativePBS.evaluate, `FormalProof4FHE.HasteBoots.NativeKeySwitch.switch, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound] do
      unless counts.getD forbidden 0 = 0 do
        throwError "checked child framing uses an independent proof-byte source, probability claim or obsolete arithmetic"
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupChildFrames.initialized_blind,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupChildFrames.initialized_key,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupChildFrames.initialized_standard] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.NativeScalarTranscriptExtension.RoundDomain, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.Domain, `FormalProof4FHE.HasteBoots.NativeLookupBodyFraming.Domain, `FormalProof4FHE.HasteBoots.NativeChildParentFraming.PacketDomain, `FormalProof4FHE.HasteBoots.NativeTranscriptFraming.Framed, `FormalProof4FHE.HasteBoots.NativeTranscriptExtension.Extends] do
            unless counts.getD forbidden 0 = 0 do
              throwError "checked child framing assumes an independent byte or framing certificate"
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupChildFrames.initialized_blind,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupChildFrames.initialized_key,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupChildFrames.initialized_standard] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial, `MvPolynomial, `FormalProof4FHE.HasteBoots.LookupExecutionOrigin.Origin, `FormalProof4FHE.HasteBoots.NativeBrakedownParameters.Geometry, `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted, `FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.Facts, `FormalProof4FHE.HasteBoots.NativeGoldBatchSourceRisk.Framed, `FormalProof4FHE.HasteBoots.CacheBackedSingleOpening.Origin, `FormalProof4FHE.HasteBoots.SingleOpeningAvailability.Framed, `FormalProof4FHE.HasteBoots.NativeGoldBatchAnySourceRisk.Accepted, `FormalProof4FHE.HasteBoots.AcceptedBatchAdaptiveCoverage.Covered, `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized child framing assumes a polynomial, source, geometry, draw or security certificate"
          unless ← isProp (← argument.fvarId!.getDecl).type do
            for forbidden in [`FormalProof4FHE.HasteBoots.NativeTranscript.Observation, `FormalProof4FHE.HasteBoots.NativeRootFamilySourceSelection.Log, `MerkleTreeExtractor.QueryLog] do
              unless counts.getD forbidden 0 = 0 do
                throwError "initialized child framing assumes an independent source/history log"
