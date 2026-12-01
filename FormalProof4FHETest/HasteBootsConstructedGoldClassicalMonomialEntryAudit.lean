module
import all FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.Context' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.Context

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.Prefix' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.Prefix

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.Prefix.outcome' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.Prefix.outcome

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.nativeContext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.nativeContext

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.afterAccumulator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.afterAccumulator

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.program

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.nativeContext_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.nativeContext_spec

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.after_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.after_origin

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.program_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.program_origin

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.initialized

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.initialized_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.initialized_terminal

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.initialized_equalities' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.initialized_equalities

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
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.program
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.program,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.afterAccumulator]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.nativeContext
    [``FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.vector,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.Built.accumulators,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.Output.plan,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.parameters]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.afterAccumulator
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.nativeContext,
     ``FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.program]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.initialized
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.program_origin,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.initialized,
     ``FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.initialized,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.nativeContext_spec]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.initialized_terminal
    [``FormalProof4FHE.HasteBoots.NativeGoldMonomialTerminal.prepare_spec,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.nativeContext_spec]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.initialized_equalities
    [``FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle.stage_geometry,
     ``FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.initialized_equalities,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.nativeContext_spec]
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.initialized,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.initialized_terminal,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.initialized_equalities] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial, `MvPolynomial, `IsPrimitiveRoot,
              `FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldPbsNttLoop.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.Contract,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized monomial endpoint assumes an independent polynomial, geometry, draw, authentication or security certificate"

namespace ConstructedGoldClassicalMonomialCases
open FormalProof4FHE.HasteBoots
open ConstructedGoldClassicalMonomialEntry
variable (ctx : ConstructedGoldClassicalMonomialEntry.Context Unit)
example : (OracleProgram.run (afterAccumulator ctx (.prior (.prior (.prior (.profileUnavailable .atomicBytes))))) (fun _ => 0)).run.2 = [] := rfl
example : (OracleProgram.run (afterAccumulator ctx (.prior (.prior (.prior (.profileUnavailable .atomicBytes))))) (fun _ => 0)).run.1 =
    .prior (.prior (.prior (.prior (.profileUnavailable .atomicBytes)))) := rfl
end ConstructedGoldClassicalMonomialCases
