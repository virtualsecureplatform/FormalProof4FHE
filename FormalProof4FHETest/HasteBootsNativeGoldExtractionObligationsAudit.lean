module
import all FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldKeySwitchExtractionAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.query

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.source

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.TerminalEquation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.TerminalEquation

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.WrongValue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.WrongValue

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.Nonvanishing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.Nonvanishing

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.folded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.folded

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.public_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.public_values

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.initialized

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.initialized_events' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.initialized_events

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.source
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedMeaning.value,
     ``FormalProof4FHE.HasteBoots.FlatMatrixFold.index]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.folded
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedFoldQuery.evaluation]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.public_values
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.prepare_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites.extraction_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchTables.checked_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.folded]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.public_values,
     ``FormalProof4FHE.HasteBoots.NativeGoldExtractionTerminalMeaning.initialized,
     ``FormalProof4FHE.HasteBoots.NativeGoldExtractionTerminalMeaning.words_eq]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.initialized_events
    [``FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.initialized]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.initialized,``FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.initialized_events] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial, `MvPolynomial, `IsPrimitiveRoot,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchLayout.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Trace,
              `FormalProof4FHE.HasteBoots.NativeGoldMatrixWeights.QueryValid,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.Contract,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid,
              `FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.TerminalEquation,
              `FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.WrongValue,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized extraction assumes an independent source, query, polynomial, geometry, draw, authentication or security certificate"

namespace NativeGoldExtractionEventCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases
open NativeGoldKeySwitchTableCases
open NativeGoldKeySwitchExtractionCases (query)
open NativeGoldExtractionObligations
private def input (cell : ℕ) : NativeGoldKeySwitchWire.Input :=
  {small with proof := {small.proof with extraction := {small.proof.extraction with
    value := ⟨(List.range 4).map (fun lane => NativePrimeRequest.goldWord (4*cell+lane)),by simp only [List.length_map,List.length_range]; decide⟩}}}
private def context (cell : ℕ) : NativeGoldKeySwitchExtraction.Context :=
  ⟨input cell,NativeGoldKeySwitchCases.tables,parent,13,0,0,0⟩
private def tables := (NativeGoldKeySwitchTables.extraction small).getD (⟨0,0,[]⟩,⟨0,0,[]⟩)
private def claim (cell : ℕ) : NativeGoldPackedZeroVerifier.Subclaim := ⟨query cell,List.replicate 4 0,List.replicate 4 1⟩
private def terminal (cell : ℕ) := (NativeGoldKeySwitchExtraction.prepare (context cell) tables (claim cell)).getD
  ⟨⟨[],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩,⟨(input cell).parameters 0,digest⟩⟩
private def work (cell : ℕ) : NativeGoldKeySwitchExtraction.Work :=
  ⟨tables,NativeGoldSingleZeroVerifier.initial parent (NativeGoldKeySwitchExtraction.shape (context cell)) (input cell).proof.extraction.zero,
    claim cell,terminal cell⟩
private def candidate (cell : ℕ) := source (context cell) (work cell) ((List.range 32).map NativePrimeRequest.goldWord)
example : TerminalEquation (context 0) (work 0) (candidate 0) := by
  refine ⟨by decide,by decide,?_⟩
  decide +kernel
example : ¬ WrongValue (context 0) (work 0) (candidate 0) := by unfold WrongValue; decide +kernel
example : WrongValue (context 0) (work 0) (fun position lane => candidate 0 position lane + 1) := by unfold WrongValue; decide +kernel
example : ¬ Nonvanishing (context 0) (work 0) (candidate 0) := by unfold Nonvanishing; decide +kernel
-- Changing a selected requested output creates a genuine cell event.
private def changed : NativeGoldKeySwitchExtraction.Context :=
  {context 0 with input := {(context 0).input with outputB := NativeGoldArithmetic.add (context 0).input.outputB 1}}
private def changedWork : NativeGoldKeySwitchExtraction.Work :=
  {work 0 with tables := (NativeGoldKeySwitchTables.extraction changed.input).getD (⟨0,0,[]⟩,⟨0,0,[]⟩)}
example : Nonvanishing changed changedWork (source changed changedWork ((List.range 32).map NativePrimeRequest.goldWord)) := by unfold Nonvanishing; decide +kernel
end NativeGoldExtractionEventCases
