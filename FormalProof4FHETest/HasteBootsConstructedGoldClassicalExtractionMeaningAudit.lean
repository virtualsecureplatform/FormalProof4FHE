module
import all FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionMeaning
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionMeaning.input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionMeaning.input

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionMeaning.initialized_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionMeaning.initialized_origin

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionMeaning.initialized_layout' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionMeaning.initialized_layout

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionMeaning.initialized_canonical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionMeaning.initialized_canonical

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
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionMeaning.initialized_origin
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.program_origin,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.initialized_dimensions]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionMeaning.initialized_layout
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionMeaning.initialized_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchLayout.constructed,
     ``FormalProof4FHE.HasteBoots.NativeGoldNandBias.value]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionMeaning.initialized_canonical
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionMeaning.initialized_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchOutputReduction.wrong_canonical_output]
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionMeaning.initialized_origin,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionMeaning.initialized_layout,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionMeaning.initialized_canonical] do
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
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.Contract,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized extraction arithmetic assumes an independent source, layout, polynomial, geometry, authentication or security certificate"
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionMeaning.initialized_canonical] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativeKeySwitch.switch, `FormalProof4FHE.HasteBoots.NativeKeySwitch.product,
        `FormalProof4FHE.HasteBoots.NativeKeySwitch.Valid, `FormalProof4FHE.HasteBoots.NativePBS.evaluate] do
      unless counts.getD forbidden 0 = 0 do
        throwError "corrected extraction arithmetic must not use the frozen positive-mask switching evaluator"

namespace ConstructedGoldClassicalExtractionMeaningCases
open FormalProof4FHE.HasteBoots
variable (ctx : ConstructedGoldClassicalKeySwitchEntry.Context Unit) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix Unit)
example : (ConstructedGoldClassicalExtractionMeaning.input ctx prior).key = ctx.monomial.accumulator.radix.ntt.switching := rfl
example : (ConstructedGoldClassicalExtractionMeaning.input ctx prior).outputA = ctx.monomial.accumulator.radix.ntt.statement.outputA := rfl
end ConstructedGoldClassicalExtractionMeaningCases
