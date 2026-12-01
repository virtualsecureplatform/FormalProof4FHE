module
import all FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixSources
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixSources.linear_uniform' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixSources.linear_uniform

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixSources.initialized_roles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixSources.initialized_roles

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixSources.RadixModels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixSources.RadixModels

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixSources.initialized_standard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixSources.initialized_standard

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixSources.LookupFailure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixSources.LookupFailure

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixSources.digit_detected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixSources.digit_detected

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
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixSources.linear_uniform
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.Spec.linear]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixSources.initialized_roles
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.initialized_standard, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.initialized_standard, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.initialized_sources, ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.radixContext_spec, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixSources.linear_uniform]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixSources.RadixModels
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixComparison.RadixModels, ``FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.Facts, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.Uniform, ``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.Assembly.linear]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixSources.initialized_standard
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixComparison.initialized_standard, ``FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.initialized_standard, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixSources.initialized_roles]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixSources.LookupFailure
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.Healing, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupIdentityValues.Covered, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.EqualityMiss, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.CompressionMiss, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.ReciprocalMiss]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixSources.digit_detected
    [``FormalProof4FHE.HasteBoots.OriginalGoldRadixSources.digit_failure]
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixSources.initialized_roles
  liftTermElabM do
    forallTelescope declaration.type fun arguments conclusion => do
      for argument in arguments do
        let counts := constants (← argument.fvarId!.getDecl).type
        for forbidden in [`FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.Spec, `FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.Facts, `FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.Spec, `FormalProof4FHE.HasteBoots.NativeGoldRadixComparisonOrigin.Record, `FormalProof4FHE.HasteBoots.NativeGoldRadixComparisonOrigin.Covered, `FormalProof4FHE.HasteBoots.LookupExecutionOrigin.Origin, `FormalProof4FHE.HasteBoots.NativeBrakedownParameters.Geometry, `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixComparison.RadixModels, `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixSources.RadixModels, `FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.Job, `FormalProof4FHE.HasteBoots.NativeSharedLookupConfig.Valid, `FormalProof4FHE.HasteBoots.NativeTranscriptFraming.Framed, `FormalProof4FHE.HasteBoots.NativeTranscriptExtension.Extends, `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target, `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.Uniform, `FormalProof4FHE.HasteBoots.DecompositionLinear.Relation, `FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.Nonmember, `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixSources.LookupFailure, `Polynomial, `MvPolynomial] do
          unless counts.getD forbidden 0 = 0 do
            throwError "initialized radix sources assume an independent analysis certificate"
        unless ← isProp (← argument.fvarId!.getDecl).type do
          for forbidden in [`FormalProof4FHE.HasteBoots.NativeTranscript.Observation, `FormalProof4FHE.HasteBoots.NativeRootFamilySourceSelection.Log, `MerkleTreeExtractor.QueryLog] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized radix sources assume independent history"
      let counts := constants conclusion
      unless counts.getD ``Or 0 == 0 && counts.getD ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.Uniform 0 == 2 do
        throwError "full linear parameter identities must cover both lookup families"
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixSources.initialized_standard
  liftTermElabM do
    forallTelescope declaration.type fun arguments conclusion => do
      for argument in arguments do
        let counts := constants (← argument.fvarId!.getDecl).type
        for forbidden in [`FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.Spec, `FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.Facts, `FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.Spec, `FormalProof4FHE.HasteBoots.NativeGoldRadixComparisonOrigin.Record, `FormalProof4FHE.HasteBoots.NativeGoldRadixComparisonOrigin.Covered, `FormalProof4FHE.HasteBoots.LookupExecutionOrigin.Origin, `FormalProof4FHE.HasteBoots.NativeBrakedownParameters.Geometry, `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixComparison.RadixModels, `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixSources.RadixModels, `FormalProof4FHE.HasteBoots.OriginalGoldLookupInitial.Job, `FormalProof4FHE.HasteBoots.NativeSharedLookupConfig.Valid, `FormalProof4FHE.HasteBoots.NativeTranscriptFraming.Framed, `FormalProof4FHE.HasteBoots.NativeTranscriptExtension.Extends, `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target, `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.Uniform, `FormalProof4FHE.HasteBoots.DecompositionLinear.Relation, `FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.Nonmember, `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixSources.LookupFailure, `Polynomial, `MvPolynomial] do
          unless counts.getD forbidden 0 = 0 do
            throwError "initialized radix sources assume an independent analysis certificate"
        unless ← isProp (← argument.fvarId!.getDecl).type do
          for forbidden in [`FormalProof4FHE.HasteBoots.NativeTranscript.Observation, `FormalProof4FHE.HasteBoots.NativeRootFamilySourceSelection.Log, `MerkleTreeExtractor.QueryLog] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized radix sources assume independent history"
      let counts := constants conclusion
      unless counts.getD ``Or 0 == 1 && counts.getD ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixSources.RadixModels 0 == 2 &&
          counts.getD ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalScalarValuesAtFirst.Bad 0 == 1 do
        throwError "initialized models must preserve both lookup families and exactly the existing exceptional event"
