module
import all FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.Context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.Context

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.loopInput' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.loopInput

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.tailProgram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.tailProgram

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.afterNtt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.afterNtt

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.program

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.after_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.after_origin

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.program_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.program_origin

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.initialized

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.initialized_sources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.initialized_sources

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.initialized_linear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.initialized_linear

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.initialized_lookup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.initialized_lookup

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
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.program
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.program,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.afterNtt]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.afterNtt
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.tailProgram]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.tailProgram
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.loop,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.loopInput]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.initialized
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.program_origin,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.initialized,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.loop_trace]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.initialized_sources
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.prepare_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.count_spec]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.initialized_linear
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.initialized_sources,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.initialized,
     ``FormalProof4FHE.HasteBoots.NativeGoldLinearWire.binding_origin,
     ``FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle.stage_geometry]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.initialized_lookup
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.initialized_lookup]
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.initialized,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.initialized_sources,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.initialized_linear,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.initialized_lookup] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial, `MvPolynomial, `IsPrimitiveRoot,
              `FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.Contract,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized radix endpoint assumes an independent polynomial, geometry, draw, authentication or security certificate"

namespace ConstructedGoldClassicalRadixCases
open FormalProof4FHE.HasteBoots
open ConstructedGoldClassicalRadixEntry
variable (ctx : ConstructedGoldClassicalRadixEntry.Context Unit)
example : (OracleProgram.run (afterNtt ctx (.prior (.profileUnavailable .atomicBytes))) (fun _ => 0)).run.2 = [] := rfl
example : (OracleProgram.run (afterNtt ctx (.prior (.profileUnavailable .atomicBytes))) (fun _ => 0)).run.1 = .prior (.prior (.profileUnavailable .atomicBytes)) := rfl
end ConstructedGoldClassicalRadixCases
