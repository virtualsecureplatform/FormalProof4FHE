module
import all FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionObligations
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionObligations.nativeContext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionObligations.nativeContext

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionObligations.initialized_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionObligations.initialized_native

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionObligations.initialized_dimensions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionObligations.initialized_dimensions

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionObligations.initialized_events' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionObligations.initialized_events

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionObligations.initialized_opening' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionObligations.initialized_opening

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
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionObligations.nativeContext
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.extractionContext,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.nativeContext]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionObligations.initialized_native
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.program_origin]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionObligations.initialized_dimensions
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionObligations.initialized_native,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.prepare_spec,
     ``FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle.stage_geometry,
     ``FormalProof4FHE.HasteBoots.NativeGoldExtractionCells.initialized_size,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionMeaning.initialized_origin]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionObligations.initialized_events
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionObligations.initialized_native,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionMeaning.initialized_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldExtractionCells.coverage]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionObligations.initialized_opening
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionObligations.initialized_native,
     ``FormalProof4FHE.HasteBoots.NativeGoldExtractionOpening.initialized]
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionObligations.initialized_native,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionObligations.initialized_dimensions,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionObligations.initialized_events,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionObligations.initialized_opening] do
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
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionObligations.initialized_events] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativeKeySwitch.switch, `FormalProof4FHE.HasteBoots.NativeKeySwitch.product,
        `FormalProof4FHE.HasteBoots.NativeKeySwitch.Valid, `FormalProof4FHE.HasteBoots.NativePBS.evaluate] do
      unless counts.getD forbidden 0 = 0 do
        throwError "extraction events must target corrected canonical negative-mask switching"

namespace ConstructedGoldClassicalExtractionEventCases
open FormalProof4FHE.HasteBoots
open ConstructedGoldClassicalExtractionObligations
variable (ctx : ConstructedGoldClassicalKeySwitchEntry.Context Unit) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix Unit)
  (reached : NativeGoldKeySwitchProgram.Reached Unit)
-- Borrow the original role eleven object, even when root bytes alias.
example : (nativeContext ctx prior reached).input.parameters 0 =
    ConstructedGoldClassicalAccumulatorEntry.parameters ctx.monomial.accumulator 11 := rfl
example : (nativeContext ctx prior reached).input.proof.extraction.value = ctx.proof.extraction.value := rfl
example : (nativeContext ctx prior reached).input.proof.coefficients = ctx.proof.coefficients := rfl
example : (nativeContext ctx prior reached).parent = reached.completed.batches.parent := rfl
end ConstructedGoldClassicalExtractionEventCases
