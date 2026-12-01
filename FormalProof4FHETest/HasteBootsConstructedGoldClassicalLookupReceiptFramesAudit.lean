module
import all FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupReceiptFrames
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupReceiptFrames.Receipts' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupReceiptFrames.Receipts

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupReceiptFrames.initialized_blind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupReceiptFrames.initialized_blind

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupReceiptFrames.initialized_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupReceiptFrames.initialized_key

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupReceiptFrames.initialized_standard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupReceiptFrames.initialized_standard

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
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupReceiptFrames.Receipts
    [``FormalProof4FHE.HasteBoots.NativeDeferredBatchFraming.ValidProgress, ``FormalProof4FHE.HasteBoots.NativeDeferredBatchReceiptDomains.Domains]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupReceiptFrames.initialized_blind
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixFullFrames.initialized_full, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.program_origin, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.program_origin, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.program_origin, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.initialized, ``FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.prepare_spec, ``FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds.stage_width, ``FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds.stage_arity, ``FormalProof4FHE.HasteBoots.NativeGoldLookupVerification.program_batches_origin, ``FormalProof4FHE.HasteBoots.NativeGoldLookupParentExtension.prepared_body, ``FormalProof4FHE.HasteBoots.NativeGoldHelperCheckedExtension.prepared_extension, ``FormalProof4FHE.HasteBoots.AllocatedSourceClaimFraming.program, ``FormalProof4FHE.HasteBoots.SourceClaimGroupCardinality.collected_group_le_one, ``FormalProof4FHE.HasteBoots.NativeDeferredBatchCheckedFrames.program, ``FormalProof4FHE.HasteBoots.NativeDeferredBatchReceiptDomains.program, ``FormalProof4FHE.HasteBoots.NativeGoldRadixFullExtension.requests_small_bounded, ``FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.linear]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupReceiptFrames.initialized_key
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.program_origin, ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.program_origin, ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.radixContext_spec, ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchLookupFrames.original_config, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchFrames.initialized_product, ``FormalProof4FHE.HasteBoots.NativeDeferredBatchReceiptDomains.program, ``FormalProof4FHE.HasteBoots.NativeDeferredBatchCheckedFrames.program]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupReceiptFrames.initialized_standard
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry.original, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupReceiptFrames.initialized_blind, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupReceiptFrames.initialized_key]
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupReceiptFrames.initialized_blind, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupReceiptFrames.initialized_key, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupReceiptFrames.initialized_standard] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupReceiptFrames.Receipts, `FormalProof4FHE.HasteBoots.NativeDeferredBatchReceiptDomains.Domains, `FormalProof4FHE.HasteBoots.NativeDeferredBatchFraming.CallFits, `FormalProof4FHE.HasteBoots.NativeDeferredBatchFraming.ValidProgress, `FormalProof4FHE.HasteBoots.NativeGoldBatchTranscriptExtension.Domain, `FormalProof4FHE.HasteBoots.NativeGoldBatchSourceRisk.Framed, `FormalProof4FHE.HasteBoots.NativeDeferredBatchVerification.Trace, `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.Uniform, `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupDecoderCut.RegistryDecoderCut, `FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.RegistryAtCut, `FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.AtCut, `FormalProof4FHE.HasteBoots.JointHashCache.project, `FormalProof4FHE.HasteBoots.NativeRootFamilyLifetime.Bad, `FormalProof4FHE.HasteBoots.GoldCommonSourceTable.Primitive, `FormalProof4FHE.HasteBoots.GoldCommonSourceTable.Capacity, `FormalProof4FHE.HasteBoots.GoldHistorySourceTable.Geometry, `Polynomial, `MvPolynomial, `FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.RegistryCached, `FormalProof4FHE.HasteBoots.NativeLookupScalarFirstRead.RegistryAtFirst, `FormalProof4FHE.HasteBoots.LookupExecutionOrigin.Origin, `FormalProof4FHE.HasteBoots.NativeSeedAncestry.Realized, `FormalProof4FHE.HasteBoots.NativeChildSeedView.HasHeader, `FormalProof4FHE.HasteBoots.NativeBrakedownParameters.Geometry, `FormalProof4FHE.HasteBoots.NativeTranscriptFraming.Framed, `FormalProof4FHE.HasteBoots.NativeTranscriptExtension.Extends, `FormalProof4FHE.HasteBoots.SeedQuoteOrder.Bad, `FormalProof4FHE.HasteBoots.ProgramContextTarget.Bad, `FormalProof4FHE.HasteBoots.CacheBackedSingleOpening.Origin, `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized context association assumes independent source, framing, ancestry, safety or security certificates"
          unless ← isProp (← argument.fvarId!.getDecl).type do
            for forbidden in [`FormalProof4FHE.HasteBoots.NativeTranscript.Observation, `FormalProof4FHE.HasteBoots.NativeRootFamilySourceSelection.Log, `MerkleTreeExtractor.QueryLog] do
              unless counts.getD forbidden 0 = 0 do
                throwError "initialized context association assumes independent history"
