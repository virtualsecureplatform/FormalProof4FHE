module
import all FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperValues
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperValues.RadixValues' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperValues.RadixValues

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperValues.initialized_blind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperValues.initialized_blind

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperValues.initialized_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperValues.initialized_key

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperValues.initialized_standard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperValues.initialized_standard

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperValues.RadixValuesAtFirst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperValues.RadixValuesAtFirst

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperValues.initialized_standard_at_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperValues.initialized_standard_at_first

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
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperValues.RadixValues
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.Values, ``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.lookupContext]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperValues.initialized_blind
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixFullFrames.initialized_full, ``FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.loop_trace, ``FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.prepare_spec, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.radix, ``FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds.stage_width, ``FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds.stage_arity]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperValues.initialized_key
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchFrames.initialized_product, ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.radixContext_spec, ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchLookupFrames.original_config, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.radix]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperValues.initialized_standard
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry.original, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperValues.initialized_blind, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperValues.initialized_key]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperValues.RadixValuesAtFirst
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.ValuesAtFirst, ``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.lookupContext]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperValues.initialized_standard_at_first
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperValues.initialized_standard, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperAtFirst.initialized_standard, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.upgrade]
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperValues.initialized_blind,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperValues.initialized_key,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperValues.initialized_standard,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperValues.initialized_standard_at_first] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments conclusion => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.NativeGoldHelperReceiptFrames.Valid, `FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.Covered, `FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.Outcome, `FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.Values, `FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.Verified, `FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.ValuesAtFirst, `FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.VerifiedAtFirst, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.Domain, `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.Domain, `FormalProof4FHE.HasteBoots.SingleOpeningAvailability.Accepted, `FormalProof4FHE.HasteBoots.SingleOpeningSamplingReceipt.Receipt, `FormalProof4FHE.HasteBoots.SingleOpeningChallengeLink.View, `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperAtFirst.DecoderCuts, `FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst.Cached, `FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst.Cuts, `FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.Declared, `FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.Bad, `FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.AtCut, `FormalProof4FHE.HasteBoots.JointHashCache.project, `Polynomial, `MvPolynomial, `FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.RegistryCached, `FormalProof4FHE.HasteBoots.NativeLookupScalarFirstRead.RegistryAtFirst, `FormalProof4FHE.HasteBoots.LookupExecutionOrigin.Origin, `FormalProof4FHE.HasteBoots.NativeSeedAncestry.Realized, `FormalProof4FHE.HasteBoots.NativeChildSeedView.HasHeader, `FormalProof4FHE.HasteBoots.NativeBrakedownParameters.Geometry, `FormalProof4FHE.HasteBoots.NativeTranscriptFraming.Framed, `FormalProof4FHE.HasteBoots.NativeTranscriptExtension.Extends, `FormalProof4FHE.HasteBoots.SeedQuoteOrder.Bad, `FormalProof4FHE.HasteBoots.ProgramContextTarget.Bad, `FormalProof4FHE.HasteBoots.CacheBackedSingleOpening.Origin, `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized context association assumes independent source, framing, ancestry, safety or security certificates"
          unless ← isProp (← argument.fvarId!.getDecl).type do
            for forbidden in [`FormalProof4FHE.HasteBoots.NativeTranscript.Observation, `FormalProof4FHE.HasteBoots.NativeRootFamilySourceSelection.Log, `MerkleTreeExtractor.QueryLog] do
              unless counts.getD forbidden 0 = 0 do
                throwError "initialized context association assumes independent history"
        let counts := constants conclusion
        if name == ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperValues.initialized_standard_at_first then
          unless counts.getD ``Or 0 == 1 && counts.getD ``FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.Bad 0 == 1 do
            throwError "all original helper cuts must share one whole-program ordering exception"
        else
          unless counts.getD ``Or 0 == 0 && counts.getD ``FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.Bad 0 == 0 do
            throwError "full initialized helper values must derive every receipt without an additional exception"
