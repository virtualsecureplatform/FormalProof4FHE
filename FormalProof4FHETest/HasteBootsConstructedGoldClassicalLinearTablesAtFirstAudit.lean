module
import all FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearTablesAtFirst
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearTablesAtFirst.RadixCuts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearTablesAtFirst.RadixCuts

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearTablesAtFirst.initialized_standard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearTablesAtFirst.initialized_standard

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearTablesAtFirst.RadixModels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearTablesAtFirst.RadixModels

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearTablesAtFirst.initialized_models' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearTablesAtFirst.initialized_models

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
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearTablesAtFirst.RadixCuts
    [``FormalProof4FHE.HasteBoots.OriginalGoldLinearContextCuts.AtFirst, ``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.linearContext]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearTablesAtFirst.initialized_standard
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixSources.initialized_roles, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearContextCuts.initialized_standard, ``FormalProof4FHE.HasteBoots.OriginalGoldLinearContextCuts.upgrade]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearTablesAtFirst.RadixModels
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearCompression.RadixModels, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearTablesAtFirst.RadixCuts]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearTablesAtFirst.initialized_models
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearTablesAtFirst.initialized_standard, ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearCompression.initialized_standard]
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearTablesAtFirst.initialized_standard
  liftTermElabM do
    forallTelescope declaration.type fun arguments conclusion => do
      for argument in arguments do
        let type := (← argument.fvarId!.getDecl).type
        let counts := constants type
        for forbidden in [`FormalProof4FHE.HasteBoots.NativeGoldLinearContextCuts.AtFirst, `FormalProof4FHE.HasteBoots.NativeGoldLinearProgramReaders.AtFirst, `FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.AtFirst, `FormalProof4FHE.HasteBoots.OriginalGoldLinearContextCuts.AtFirst, `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearContextCuts.RadixCuts, `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearTablesAtFirst.RadixCuts, `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearTablesAtFirst.RadixModels, `FormalProof4FHE.HasteBoots.NativeGoldLinearReaders.Reader, `FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.AtCut, `FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.CachedAtFirst, `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.Uniform, `FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.Facts, `FormalProof4FHE.HasteBoots.NativeTranscriptFraming.Framed, `FormalProof4FHE.HasteBoots.NativeTranscriptExtension.Extends, `FormalProof4FHE.HasteBoots.FreshShakeTail.Fresh, `FormalProof4FHE.HasteBoots.ProgramFirstStreamRead.First, `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target, `FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.Common, `FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.Spec, `FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.Facts, `FormalProof4FHE.HasteBoots.SingleOpeningAvailability.Accepted, `FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs.Source, `Polynomial, `MvPolynomial] do
          unless counts.getD forbidden 0 == 0 do
            throwError "initialized context/table cuts assume an independent origin, PP, source, first-read, framing or entropy certificate"
        unless ← isProp type do
          for forbidden in [`FormalProof4FHE.HasteBoots.NativeTranscript.Observation,
              `FormalProof4FHE.HasteBoots.NativeRootFamilySourceSelection.Log, `MerkleTreeExtractor.QueryLog] do
            unless counts.getD forbidden 0 == 0 do
              throwError "initialized context/table cuts assume independent history or decoder logs"
      let counts := constants conclusion
      unless counts.getD ``Or 0 == 1 && counts.getD ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearTablesAtFirst.RadixCuts 0 == 2 &&
          counts.getD ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalScalarValuesAtFirst.Bad 0 == 1 do
        throwError "both original initialized families must retain exactly the existing single exceptional event"
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearTablesAtFirst.initialized_models
  liftTermElabM do
    forallTelescope declaration.type fun arguments conclusion => do
      for argument in arguments do
        let type := (← argument.fvarId!.getDecl).type
        let counts := constants type
        for forbidden in [`FormalProof4FHE.HasteBoots.NativeGoldLinearContextCuts.AtFirst, `FormalProof4FHE.HasteBoots.NativeGoldLinearProgramReaders.AtFirst, `FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.AtFirst, `FormalProof4FHE.HasteBoots.OriginalGoldLinearContextCuts.AtFirst, `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearContextCuts.RadixCuts, `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearTablesAtFirst.RadixCuts, `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearTablesAtFirst.RadixModels, `FormalProof4FHE.HasteBoots.NativeGoldLinearReaders.Reader, `FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.AtCut, `FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.CachedAtFirst, `FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles.Uniform, `FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.Facts, `FormalProof4FHE.HasteBoots.NativeTranscriptFraming.Framed, `FormalProof4FHE.HasteBoots.NativeTranscriptExtension.Extends, `FormalProof4FHE.HasteBoots.FreshShakeTail.Fresh, `FormalProof4FHE.HasteBoots.ProgramFirstStreamRead.First, `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target, `FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.Common, `FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.Spec, `FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.Facts, `FormalProof4FHE.HasteBoots.SingleOpeningAvailability.Accepted, `FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs.Source, `Polynomial, `MvPolynomial] do
          unless counts.getD forbidden 0 == 0 do
            throwError "initialized context/table cuts assume an independent origin, PP, source, first-read, framing or entropy certificate"
        unless ← isProp type do
          for forbidden in [`FormalProof4FHE.HasteBoots.NativeTranscript.Observation,
              `FormalProof4FHE.HasteBoots.NativeRootFamilySourceSelection.Log, `MerkleTreeExtractor.QueryLog] do
            unless counts.getD forbidden 0 == 0 do
              throwError "initialized context/table cuts assume independent history or decoder logs"
      let counts := constants conclusion
      unless counts.getD ``Or 0 == 1 && counts.getD ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearTablesAtFirst.RadixModels 0 == 2 &&
          counts.getD ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalScalarValuesAtFirst.Bad 0 == 1 do
        throwError "both original initialized families must retain exactly the existing single exceptional event"
