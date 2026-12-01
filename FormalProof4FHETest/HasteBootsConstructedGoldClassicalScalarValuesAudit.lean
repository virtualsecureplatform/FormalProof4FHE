module
import all FormalProof4FHE.HasteBoots.ConstructedGoldClassicalScalarValues
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalScalarValues.RadixValues' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalScalarValues.RadixValues

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalScalarValues.initialized_blind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalScalarValues.initialized_blind

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalScalarValues.initialized_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalScalarValues.initialized_key

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalScalarValues.initialized_standard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalScalarValues.initialized_standard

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
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalScalarValues.RadixValues
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.Values, ``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.lookupContext]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalScalarValues.initialized_blind
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.initialized_blind, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupReceiptFrames.initialized_blind, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.program_origin, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.program_origin, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.program_origin, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.program_origin, ``FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.loop_trace, ``FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.Trace.receipts, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.radix]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalScalarValues.initialized_key
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.program_origin, ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.program_origin, ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.program_observations, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.initialized_key, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupReceiptFrames.initialized_key, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.radix]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalScalarValues.initialized_standard
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry.original, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalScalarValues.initialized_blind, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalScalarValues.initialized_key]
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalScalarValues.RadixValues, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalScalarValues.initialized_blind, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalScalarValues.initialized_key, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalScalarValues.initialized_standard] do
    let counts := constants (← body name)
    for forbidden in [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.context, ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext.registry] do
      unless counts.getD forbidden 0 = 0 do
        throwError "scalar values must preserve the actual original caller and registry"
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalScalarValues.initialized_blind, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalScalarValues.initialized_key, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalScalarValues.initialized_standard] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments conclusion => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.Covered, `FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.ScalarOutcome, `FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.Verified, `FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues.Values, `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalScalarValues.RadixValues, `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupReceiptFrames.Receipts, `FormalProof4FHE.HasteBoots.NativeGoldBatchAnySourceRisk.Accepted, `FormalProof4FHE.HasteBoots.ObservationReplay.Agrees, `List.Sublist, `FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarTerminals.Terminals, `FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarTerminals.Recovered, `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalScalarTerminals.RadixTerminals, `FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarOpening.Terminal, `FormalProof4FHE.HasteBoots.LookupExecutionJob.Job, `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalSourceReceipts.AllocatedSources, `FormalProof4FHE.HasteBoots.NativeGoldRadixSourceReceipts.Sources, `FormalProof4FHE.HasteBoots.LookupSourceParameterAssociation.Associated, `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.Uniform, `FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.RegistryAtCut, `FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.AtCut, `FormalProof4FHE.HasteBoots.JointHashCache.project, `FormalProof4FHE.HasteBoots.NativeRootFamilyLifetime.Bad, `FormalProof4FHE.HasteBoots.GoldCommonSourceTable.Primitive, `FormalProof4FHE.HasteBoots.GoldCommonSourceTable.Capacity, `FormalProof4FHE.HasteBoots.GoldHistorySourceTable.Geometry, `Polynomial, `MvPolynomial, `FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.RegistryCached, `FormalProof4FHE.HasteBoots.NativeLookupScalarFirstRead.RegistryAtFirst, `FormalProof4FHE.HasteBoots.LookupExecutionOrigin.Origin, `FormalProof4FHE.HasteBoots.NativeSeedAncestry.Realized, `FormalProof4FHE.HasteBoots.NativeChildSeedView.HasHeader, `FormalProof4FHE.HasteBoots.NativeBrakedownParameters.Geometry, `FormalProof4FHE.HasteBoots.NativeTranscriptFraming.Framed, `FormalProof4FHE.HasteBoots.NativeTranscriptExtension.Extends, `FormalProof4FHE.HasteBoots.SeedQuoteOrder.Bad, `FormalProof4FHE.HasteBoots.ProgramContextTarget.Bad, `FormalProof4FHE.HasteBoots.CacheBackedSingleOpening.Origin, `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized context association assumes independent source, framing, ancestry, safety or security certificates"
          unless ← isProp (← argument.fvarId!.getDecl).type do
            for forbidden in [`FormalProof4FHE.HasteBoots.NativeTranscript.Observation, `FormalProof4FHE.HasteBoots.NativeRootFamilySourceSelection.Log, `MerkleTreeExtractor.QueryLog] do
              unless counts.getD forbidden 0 = 0 do
                throwError "initialized context association assumes independent history"
        let counts := constants conclusion
        unless counts.getD ``Or 0 == 1 && counts.getD ``FormalProof4FHE.HasteBoots.NativeRootFamilyLifetime.Bad 0 == 1 do
          throwError "all original lookups must share one whole-program hash event"
