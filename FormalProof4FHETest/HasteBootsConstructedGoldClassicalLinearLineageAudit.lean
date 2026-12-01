module
import all FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearLineage
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearLineage.RadixLineage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearLineage.RadixLineage

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearLineage.initialized_standard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearLineage.initialized_standard

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearLineage.RadixModels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearLineage.RadixModels

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearLineage.initialized_models' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearLineage.initialized_models

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearLineage.Unnamed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearLineage.Unnamed

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearLineage.unnamed_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearLineage.unnamed_subset

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearLineage.unnamed_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearLineage.unnamed_le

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
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearLineage.RadixLineage
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearProgramLineage.Facts]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearLineage.initialized_standard
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearViews.initialized_standard, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.program_origin, ``FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.Trace.receipts, ``FormalProof4FHE.HasteBoots.NativeGoldLinearProgramLineage.radix]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearLineage.RadixModels
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearViews.RadixModels, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearLineage.RadixLineage]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearLineage.initialized_models
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearLineage.initialized_standard, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearViews.initialized_models]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearLineage.Unnamed
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry.program, ``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.linearContext, ``FormalProof4FHE.HasteBoots.NativeGoldLinearProgramLineage.Unnamed]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearLineage.unnamed_subset
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearLineage.initialized_standard, ``FormalProof4FHE.HasteBoots.NativeGoldLinearProgramLineage.covers]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearLineage.unnamed_le
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearLineage.unnamed_subset, ``FormalProof4FHE.HasteBoots.ProgramReceiptCoverage.bad_le]
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearLineage.initialized_standard,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearLineage.initialized_models] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments conclusion => do
        for argument in arguments do
          let type := (← argument.fvarId!.getDecl).type
          let counts := constants type
          for forbidden in [`FormalProof4FHE.HasteBoots.NativeGoldLinearProgramViews.Views, `FormalProof4FHE.HasteBoots.NativeGoldLinearReaders.Reader, `FormalProof4FHE.HasteBoots.NativeGoldLinearContextCuts.AtFirst, `FormalProof4FHE.HasteBoots.NativeTranscriptFraming.Framed, `FormalProof4FHE.HasteBoots.NativeTranscriptExtension.Extends, `FormalProof4FHE.HasteBoots.ProgramFirstStreamRead.First, `FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs.Source, `FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.Common, `FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.Spec, `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.Uniform] do
            unless counts.getD forbidden 0 == 0 do
              throwError "initialized views must derive native origins, framing, readers and views"
          unless ← isProp type do
            for forbidden in [`FormalProof4FHE.HasteBoots.NativeTranscript.Observation,
                `FormalProof4FHE.HasteBoots.NativeRootFamilySourceSelection.Log, `MerkleTreeExtractor.QueryLog] do
              unless counts.getD forbidden 0 == 0 do
                throwError "initialized views assume an independent history"
        let counts := constants conclusion
        if name == ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearLineage.initialized_standard then
          unless counts.getD ``Or 0 == 0 && counts.getD ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearLineage.RadixLineage 0 == 2 do
            throwError "both actual families must have unconditional views"
        else
          unless counts.getD ``Or 0 == 1 && counts.getD ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearLineage.RadixModels 0 == 2 &&
              counts.getD ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalScalarValuesAtFirst.Bad 0 == 1 do
            throwError "models must retain exactly the existing single bad event"
