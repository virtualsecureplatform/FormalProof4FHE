module
import all FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupRounds
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupRounds.RadixModels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupRounds.RadixModels

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupRounds.initialized_rounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupRounds.initialized_rounds

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupRounds.initialized_standard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupRounds.initialized_standard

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
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupRounds.RadixModels
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupFactors.RadixModels, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.Rounds, ``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.lookupContext]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupRounds.initialized_rounds
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.program_origin, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.program_origin, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.program_origin, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.initialized, ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.program_origin, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.radix]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupRounds.initialized_standard
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupFactors.initialized_standard, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupRounds.initialized_rounds]
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupRounds.initialized_rounds,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupRounds.initialized_standard] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments conclusion => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.Rounds, `FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.Reader, `FormalProof4FHE.HasteBoots.NativeScalarBatchHistory.Chain, `FormalProof4FHE.HasteBoots.ScalarCompletedOrigin.Produced, `FormalProof4FHE.HasteBoots.OriginalGoldLookupFactorCuts.Models, `FormalProof4FHE.HasteBoots.OriginalGoldLookupFactorCuts.Stable, `FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValuesAtFirst.ValuesAtFirst, `FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.ValuesAtFirst, `FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.sourceAt, `FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.helperAt, `FormalProof4FHE.HasteBoots.NativeGoldHelperReceiptFrames.Valid, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.Domain, `FormalProof4FHE.HasteBoots.SingleOpeningAvailability.Accepted, `FormalProof4FHE.HasteBoots.SingleOpeningSamplingReceipt.Receipt, `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperAtFirst.DecoderCuts, `FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst.Cached, `FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst.Cuts, `FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.Declared, `FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.Bad, `FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.AtCut, `FormalProof4FHE.HasteBoots.JointHashCache.project, `Polynomial, `MvPolynomial, `FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.RegistryCached, `FormalProof4FHE.HasteBoots.NativeLookupScalarFirstRead.RegistryAtFirst, `FormalProof4FHE.HasteBoots.LookupExecutionOrigin.Origin, `FormalProof4FHE.HasteBoots.NativeSeedAncestry.Realized, `FormalProof4FHE.HasteBoots.NativeChildSeedView.HasHeader, `FormalProof4FHE.HasteBoots.NativeBrakedownParameters.Geometry, `FormalProof4FHE.HasteBoots.NativeTranscriptFraming.Framed, `FormalProof4FHE.HasteBoots.NativeTranscriptExtension.Extends, `FormalProof4FHE.HasteBoots.SeedQuoteOrder.Bad, `FormalProof4FHE.HasteBoots.ProgramContextTarget.Bad, `FormalProof4FHE.HasteBoots.CacheBackedSingleOpening.Origin, `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized context association assumes independent source, framing, ancestry, safety or security certificates"
          unless ← isProp (← argument.fvarId!.getDecl).type do
            for forbidden in [`FormalProof4FHE.HasteBoots.NativeTranscript.Observation, `FormalProof4FHE.HasteBoots.NativeRootFamilySourceSelection.Log, `MerkleTreeExtractor.QueryLog] do
              unless counts.getD forbidden 0 = 0 do
                throwError "initialized context association assumes independent history"
        let counts := constants conclusion
        if name == ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupRounds.initialized_standard then
          unless counts.getD ``Or 0 == 1 && counts.getD ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalScalarValuesAtFirst.Bad 0 == 1 do
            throwError "all original lookups must share the whole-program ordering exception"
        else
          unless counts.getD ``Or 0 == 0 && counts.getD ``FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.Rounds 0 == 2 do
            throwError "native round provenance must hold for both initialized lookup families without an exception"
