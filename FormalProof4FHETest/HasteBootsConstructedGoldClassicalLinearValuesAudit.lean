module
import all FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearValues
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearValues.RadixValues' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearValues.RadixValues

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearValues.initialized_standard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearValues.initialized_standard

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearValues.RadixModels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearValues.RadixModels

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearValues.initialized_models' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearValues.initialized_models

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
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearValues.RadixValues
    [``FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.Values, ``FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.Common, ``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.linearContext]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearValues.initialized_standard
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixSources.initialized_roles, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixFullFrames.initialized_full, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchFrames.initialized_product, ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.radixContext_spec, ``FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.Trace.receipts, ``FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.radix]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearValues.RadixModels
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixSources.RadixModels, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearValues.RadixValues]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearValues.initialized_models
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixSources.initialized_standard, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearValues.initialized_standard]
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearValues.initialized_standard
  liftTermElabM do
    forallTelescope declaration.type fun arguments conclusion => do
      for argument in arguments do
        let counts := constants (← argument.fvarId!.getDecl).type
        for forbidden in [`FormalProof4FHE.HasteBoots.NativeGoldLinearReceipts.Record, `FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.Facts, `FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptFrames.Valid, `FormalProof4FHE.HasteBoots.ConstructedGoldNativeRowOpening.Correct, `FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.Verified, `FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.Values, `FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.Common, `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearValues.RadixValues, `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixSources.RadixModels, `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearValues.RadixModels, `FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.Spec, `FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.Facts, `FormalProof4FHE.HasteBoots.NativeGoldRadixComparisonOrigin.Covered, `FormalProof4FHE.HasteBoots.LookupExecutionOrigin.Origin, `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.Uniform, `FormalProof4FHE.HasteBoots.SingleOpeningAvailability.Framed, `FormalProof4FHE.HasteBoots.SingleOpeningAvailability.Accepted, `FormalProof4FHE.HasteBoots.SingleOpeningSamplingReceipt.Receipt, `FormalProof4FHE.HasteBoots.CacheBackedSingleOpening.Origin, `FormalProof4FHE.HasteBoots.NativeTranscriptFraming.Framed, `FormalProof4FHE.HasteBoots.NativeTranscriptExtension.Extends, `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Checked, `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target, `FormalProof4FHE.HasteBoots.DecompositionLinear.Relation, `FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.Nonmember, `Polynomial, `MvPolynomial] do
          unless counts.getD forbidden 0 = 0 do
            throwError "initialized linear values assume independent sources, queries, draws, framing, acceptance or security certificates"
        unless ← isProp (← argument.fvarId!.getDecl).type do
          for forbidden in [`FormalProof4FHE.HasteBoots.NativeTranscript.Observation, `FormalProof4FHE.HasteBoots.NativeRootFamilySourceSelection.Log, `MerkleTreeExtractor.QueryLog] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized linear values assume independent history"
      let counts := constants conclusion
      unless counts.getD ``Or 0 == 0 && counts.getD ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearValues.RadixValues 0 == 2 do
        throwError "both initialized linear families must derive values and common query without a supplied exception"
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearValues.initialized_models
  liftTermElabM do
    forallTelescope declaration.type fun arguments conclusion => do
      for argument in arguments do
        let counts := constants (← argument.fvarId!.getDecl).type
        for forbidden in [`FormalProof4FHE.HasteBoots.NativeGoldLinearReceipts.Record, `FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.Facts, `FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptFrames.Valid, `FormalProof4FHE.HasteBoots.ConstructedGoldNativeRowOpening.Correct, `FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.Verified, `FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.Values, `FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.Common, `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearValues.RadixValues, `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixSources.RadixModels, `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearValues.RadixModels, `FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.Spec, `FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.Facts, `FormalProof4FHE.HasteBoots.NativeGoldRadixComparisonOrigin.Covered, `FormalProof4FHE.HasteBoots.LookupExecutionOrigin.Origin, `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.Uniform, `FormalProof4FHE.HasteBoots.SingleOpeningAvailability.Framed, `FormalProof4FHE.HasteBoots.SingleOpeningAvailability.Accepted, `FormalProof4FHE.HasteBoots.SingleOpeningSamplingReceipt.Receipt, `FormalProof4FHE.HasteBoots.CacheBackedSingleOpening.Origin, `FormalProof4FHE.HasteBoots.NativeTranscriptFraming.Framed, `FormalProof4FHE.HasteBoots.NativeTranscriptExtension.Extends, `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Checked, `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target, `FormalProof4FHE.HasteBoots.DecompositionLinear.Relation, `FormalProof4FHE.HasteBoots.OriginalGoldLookupMembership.Nonmember, `Polynomial, `MvPolynomial] do
          unless counts.getD forbidden 0 = 0 do
            throwError "initialized linear values assume independent sources, queries, draws, framing, acceptance or security certificates"
        unless ← isProp (← argument.fvarId!.getDecl).type do
          for forbidden in [`FormalProof4FHE.HasteBoots.NativeTranscript.Observation, `FormalProof4FHE.HasteBoots.NativeRootFamilySourceSelection.Log, `MerkleTreeExtractor.QueryLog] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized linear values assume independent history"
      let counts := constants conclusion
      unless counts.getD ``Or 0 == 1 && counts.getD ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearValues.RadixModels 0 == 2 &&
          counts.getD ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalScalarValuesAtFirst.Bad 0 == 1 do
        throwError "linear models must retain both families and exactly the preceding exceptional event"
