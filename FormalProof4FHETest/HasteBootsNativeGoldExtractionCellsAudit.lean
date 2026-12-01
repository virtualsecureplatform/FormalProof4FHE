module
import all FormalProof4FHE.HasteBoots.NativeGoldExtractionCells
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldExtractionObligationsAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldExtractionCells.coordinates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldExtractionCells.coordinates

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldExtractionCells.coordinates_val' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldExtractionCells.coordinates_val

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldExtractionCells.candidate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldExtractionCells.candidate

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldExtractionCells.cell_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldExtractionCells.cell_at

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldExtractionCells.false_cell_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldExtractionCells.false_cell_iff

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldExtractionCells.initialized_size' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldExtractionCells.initialized_size

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldExtractionCells.coverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldExtractionCells.coverage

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldExtractionCells.candidate
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputReduction.flat,
     ``FormalProof4FHE.HasteBoots.NativeGoldExtractionCells.coordinates]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldExtractionCells.cell_at
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputReduction.cell,
     ``FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.source]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldExtractionCells.false_cell_iff
    [``FormalProof4FHE.HasteBoots.NativeGoldExtractionCells.cell_at]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldExtractionCells.initialized_size
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.prepare_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites.extraction_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites.fold_lengths,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchTables.checked_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedFoldQuery.domain,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedFold.validate_iff]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldExtractionCells.coverage
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputReduction.wrong_canonical_output,
     ``FormalProof4FHE.HasteBoots.NativeGoldExtractionCells.initialized_size,
     ``FormalProof4FHE.HasteBoots.NativeGoldExtractionCells.false_cell_iff,
     ``FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.initialized_events]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldExtractionCells.initialized_size] do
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
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldExtractionCells.coverage] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativeKeySwitch.switch, `FormalProof4FHE.HasteBoots.NativeKeySwitch.product,
        `FormalProof4FHE.HasteBoots.NativeKeySwitch.Valid, `FormalProof4FHE.HasteBoots.NativePBS.evaluate] do
      unless counts.getD forbidden 0 = 0 do
        throwError "extraction events must target corrected canonical negative-mask switching"

namespace NativeGoldExtractionCellCases
open FormalProof4FHE.HasteBoots
open NativeGoldExtractionEventCases
open NativeGoldExtractionCells
private def increment : NativeBlindRotation.Cipher NativeFields.goldilocksModulus 16 :=
  fun half position => if half then (16+position.val : ℕ) else (position.val : ℕ)
private theorem packing : 2^(work 0).claim.query.length*((context 0).input.parameters 0).width.val = 2*(context 0).input.key.config.n.val := by decide
private def allOnes : MatrixFold.Cube (work 0).claim.query.length := (true,true,true,())
private def allZeros : MatrixFold.Cube (work 0).claim.query.length := (false,false,false,())
example : (coordinates (context 0) (work 0) packing (allOnes,⟨3,by decide⟩)).val = 31 := by decide +kernel
example : (coordinates (context 0) (work 0) packing (allZeros,⟨3,by decide⟩)).val = 3 := by decide +kernel
example : List.ofFn (fun lane => candidate (context 0) (work 0) packing increment allOnes lane) =
    ([28,29,30,31] : List NativeFields.Goldilocks) := by decide +kernel
example : ¬ NativeGoldExtractionObligations.Nonvanishing (context 0) (work 0)
    (candidate (context 0) (work 0) packing increment) := by unfold NativeGoldExtractionObligations.Nonvanishing; decide +kernel
end NativeGoldExtractionCellCases
