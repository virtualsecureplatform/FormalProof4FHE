module
import all FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.Context' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.Context

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.parameters' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.parameters

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.setup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.setup

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.accumulator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.accumulator

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.Built' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.Built

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.build

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.nativeContext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.nativeContext

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.afterRadix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.afterRadix

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.program

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.accumulator_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.accumulator_spec

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.build_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.build_spec

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.build_parameters' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.build_parameters

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.after_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.after_origin

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.program_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.program_origin

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.initialized

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.initialized_shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.initialized_shape

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.initialized_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.initialized_queries

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.initialized_lanes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.initialized_lanes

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
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.build
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.accumulatorFrom,
     ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.construct,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.vector]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.program
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.program,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.afterRadix]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.afterRadix
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.build,
     ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.program,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.nativeContext]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.initialized
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.program_origin,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalRadixEntry.initialized,
     ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.initialized,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.build_spec]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.initialized_queries
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.build_parameters,
     ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.binding_origin,
     ``FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle.stage_geometry]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.initialized_lanes
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.initialized,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.initialized_queries]
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.initialized,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.initialized_shape,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.initialized_queries,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.initialized_lanes] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial, `MvPolynomial, `IsPrimitiveRoot,
              `FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldAccumulatorChecks.LaneFacts,
              `FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.Contract,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized accumulator endpoint assumes an independent polynomial, geometry, draw, authentication or security certificate"

namespace ConstructedGoldClassicalAccumulatorCases
open FormalProof4FHE.HasteBoots
open ConstructedGoldClassicalAccumulatorEntry
variable (ctx : ConstructedGoldClassicalAccumulatorEntry.Context Unit)
example : (OracleProgram.run (afterRadix ctx (.prior (.prior (.profileUnavailable .atomicBytes)))) (fun _ => 0)).run.2 = [] := rfl
example : (OracleProgram.run (afterRadix ctx (.prior (.prior (.profileUnavailable .atomicBytes)))) (fun _ => 0)).run.1 =
  .prior (.prior (.prior (.profileUnavailable .atomicBytes))) := rfl
end ConstructedGoldClassicalAccumulatorCases
