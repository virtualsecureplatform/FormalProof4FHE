module
import all FormalProof4FHE.HasteBoots.NativeGoldRadixLayout
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.Spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.Spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.radix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.radix

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.linearSource' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.linearSource

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.comparisonSource' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.comparisonSource

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.input_source' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.input_source

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.comparison_source' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.comparison_source

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.relationValues' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.relationValues

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.relations_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.relations_value

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.Facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.Facts

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.facts

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.initialized_standard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.initialized_standard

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.radix
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.program_origin, ``FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.geometry_spec, ``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.assemble_spec]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.linearSource
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.Spec.linearCount, ``List.get]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.comparisonSource
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.Spec.registryCount, ``List.get]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.input_source
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.Spec.linear]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.comparison_source
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.Spec.linear]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.relations_value
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.relations, ``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.termsFrom_value, ``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.fieldTerms_power, ``FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.checked_spec, ``FormalProof4FHE.HasteBoots.NativeGoldArithmetic.neg_value, ``FormalProof4FHE.HasteBoots.NativeGoldRadixComparison.count_enough]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.facts
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.radix, ``FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.relations_value, ``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.program_origin]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.initialized_standard
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.program_origin, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.program_origin, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.program_origin, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.initialized, ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.program_origin, ``FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.facts]
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.initialized_standard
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
      unless counts.getD ``Or 0 == 0 && counts.getD ``FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.Facts 0 == 2 do
        throwError "native layout and relations must cover both lookup families without an exception"
  let counts := constants (← getConstInfo ``FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.Spec.mk).type
  for dependency in [``FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.count, ``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.Assembly.linear,
      ``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.Assembly.registry, ``FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.Input.source] do
    unless counts.getD dependency 0 > 0 do
      throwError "layout must retain literal original source objects and count"

namespace FormalProof4FHE.HasteBoots.NativeRadixLinearCases
private def config : NativeGoldRadixBinding.Config := ⟨⟨8,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩⟩

-- Native words retain the negative input coefficient, ascending powers,
-- and the first/last borrow positions in the full eighteen-source registry.
example : (NativeGoldRadixConstruction.relations config).map (fun relations =>
    relations.val.map (fun relation => relation.val.map (fun term => (term.1.val,term.2.val)))) =
    some [[(18446744069414584320,0),(1,1),(256,2),(65536,3),(16777216,4),
      (4294967296,5),(1099511627776,6),(281474976710656,7),(72057594037927936,8)],[(1,9)],[(1,17)]] := by decide +kernel
example : NativeGoldRadixConstruction.relations {config with repetitions := ⟨0,by decide⟩} = none := by decide +kernel
example : NativeGoldRadixConstruction.relations {config with logicalLength := ⟨0,by decide⟩} = none := by decide +kernel
end FormalProof4FHE.HasteBoots.NativeRadixLinearCases
