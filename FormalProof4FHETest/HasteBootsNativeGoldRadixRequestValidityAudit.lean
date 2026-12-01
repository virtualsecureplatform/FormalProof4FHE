module
import all FormalProof4FHE.HasteBoots.NativeGoldRadixRequestValidity
import all FormalProof4FHETest.HasteBootsSmoke
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixRequestValidity.request' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixRequestValidity.request

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixRequestValidity.requests' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixRequestValidity.requests

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixRequestValidity.radix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixRequestValidity.radix

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixRequestValidity.initialized_standard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixRequestValidity.initialized_standard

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixRequestValidity.request
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.request, ``FormalProof4FHE.HasteBoots.NativeTupleLookupConfig.valid_iff]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixRequestValidity.requests
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.requests_spec, ``FormalProof4FHE.HasteBoots.NativeGoldRadixRequestValidity.request]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixRequestValidity.radix
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.program_origin, ``FormalProof4FHE.HasteBoots.NativeGoldRadixRequestValidity.requests]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixRequestValidity.initialized_standard
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.program_origin, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.program_origin, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.program_origin, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.initialized, ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.program_origin, ``FormalProof4FHE.HasteBoots.NativeGoldRadixRequestValidity.radix]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldRadixRequestValidity.initialized_standard] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments conclusion => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.Job, `FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.FalsePair, `FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.EqualityMiss, `FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.Nonmember, `FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.Healing, `FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.CompressionMiss, `FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.ReciprocalMiss, `FormalProof4FHE.HasteBoots.NativeSharedLookupConfig.Valid, `FormalProof4FHE.HasteBoots.NativeTupleLookupConfig.Spec, `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupCoveredHealing.RadixModels, `FormalProof4FHE.HasteBoots.OriginalGoldLookupJobValues.SourceCovered, `FormalProof4FHE.HasteBoots.OriginalGoldLookupIdentityValues.Covered, `FormalProof4FHE.HasteBoots.OriginalGoldLookupCoveredHealing.Consequences, `FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.HelperCovered, `FormalProof4FHE.HasteBoots.OriginalGoldLookupTerminalEquations.Wrong, `FormalProof4FHE.HasteBoots.OriginalGoldLookupAcceptedHealing.Consequences, `FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.Rounds, `FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.Reader, `FormalProof4FHE.HasteBoots.NativeScalarBatchHistory.Chain, `FormalProof4FHE.HasteBoots.ScalarCompletedOrigin.Produced, `FormalProof4FHE.HasteBoots.OriginalGoldLookupFactorCuts.Models, `FormalProof4FHE.HasteBoots.OriginalGoldLookupFactorCuts.Stable, `FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValuesAtFirst.ValuesAtFirst, `FormalProof4FHE.HasteBoots.OriginalGoldLookupHelperValues.ValuesAtFirst, `FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.sourceAt, `FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.helperAt, `FormalProof4FHE.HasteBoots.NativeGoldHelperReceiptFrames.Valid, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.Domain, `FormalProof4FHE.HasteBoots.SingleOpeningAvailability.Accepted, `FormalProof4FHE.HasteBoots.SingleOpeningSamplingReceipt.Receipt, `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalHelperAtFirst.DecoderCuts, `FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst.Cached, `FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst.Cuts, `FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.Declared, `FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.Bad, `FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.AtCut, `FormalProof4FHE.HasteBoots.JointHashCache.project, `Polynomial, `MvPolynomial, `FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.RegistryCached, `FormalProof4FHE.HasteBoots.NativeLookupScalarFirstRead.RegistryAtFirst, `FormalProof4FHE.HasteBoots.LookupExecutionOrigin.Origin, `FormalProof4FHE.HasteBoots.NativeSeedAncestry.Realized, `FormalProof4FHE.HasteBoots.NativeChildSeedView.HasHeader, `FormalProof4FHE.HasteBoots.NativeBrakedownParameters.Geometry, `FormalProof4FHE.HasteBoots.NativeTranscriptFraming.Framed, `FormalProof4FHE.HasteBoots.NativeTranscriptExtension.Extends, `FormalProof4FHE.HasteBoots.SeedQuoteOrder.Bad, `FormalProof4FHE.HasteBoots.ProgramContextTarget.Bad, `FormalProof4FHE.HasteBoots.CacheBackedSingleOpening.Origin, `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized context association assumes independent source, framing, ancestry, safety or security certificates"
          unless ← isProp (← argument.fvarId!.getDecl).type do
            for forbidden in [`FormalProof4FHE.HasteBoots.NativeTranscript.Observation, `FormalProof4FHE.HasteBoots.NativeRootFamilySourceSelection.Log, `MerkleTreeExtractor.QueryLog] do
              unless counts.getD forbidden 0 = 0 do
                throwError "initialized context association assumes independent history"
        let counts := constants conclusion
        unless counts.getD ``Or 0 == 0 && counts.getD ``FormalProof4FHE.HasteBoots.NativeSharedLookupConfig.Valid 0 == 2 do
          throwError "original native configuration validity must be derived for both lookup families without an exception"

namespace FormalProof4FHE.HasteBoots.OriginalRadixConfigCases
private def small : NativeGoldRadixBinding.Config := ⟨⟨2,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩

-- Native construction retains the actual three source addresses, table row
-- order, logical length and repetitions; this is not a rebuilt request.
example : (NativeGoldRadixConstruction.request small 32 0).map (fun request =>
    (request.sourceSlots.val.map Fin.val,
      request.config.table.val.map (fun row => row.val.map Fin.val),
      request.config.logicalLength.val,request.config.repetitions.val)) =
    some ([0,32,33],[[0,0,0],[0,1,1],[1,0,1],[1,1,1],[2,0,1],[2,1,1],[3,0,1],[3,1,1]],4,1) := by decide +kernel
example : NativeGoldRadixConstruction.request {small with repetitions := ⟨0,by decide⟩} 32 0 = none := by decide +kernel
end FormalProof4FHE.HasteBoots.OriginalRadixConfigCases
