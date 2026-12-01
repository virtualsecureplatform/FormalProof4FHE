module
import all FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.Context' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.Context

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.Prefix' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.Prefix

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.Prefix.outcome' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.Prefix.outcome

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.nativeContext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.nativeContext

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.afterMonomial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.afterMonomial

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.program

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.after_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.after_origin

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.program_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.program_origin

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.initialized

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.initialized_sources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.initialized_sources

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.initialized_dimensions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.initialized_dimensions

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.initialized_sampling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.initialized_sampling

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
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.program
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.program,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.afterMonomial]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.nativeContext
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.parameters,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalNttEntry.Context.switching,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.Built.final,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsSetupWire.Statement.outputA,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsSetupWire.Statement.outputB]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.afterMonomial
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.nativeContext,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.program]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.initialized
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.program_origin,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalMonomialEntry.initialized,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.initialized]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.initialized_sources
    [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.program_origin,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalAccumulatorEntry.build_spec]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.initialized_dimensions
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.build_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.start_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBinding.preflight_origin,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.initialized_sources]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.initialized_sampling
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.initialized,
     ``FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle.stage_geometry,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.initialized_equalities]
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.initialized,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.initialized_sources,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.initialized_dimensions,``FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchEntry.initialized_sampling] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial, `MvPolynomial, `IsPrimitiveRoot,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.Contract,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized key-switch endpoint assumes an independent polynomial, geometry, draw, authentication or security certificate"

namespace ConstructedGoldClassicalKeySwitchCases
open FormalProof4FHE.HasteBoots
open ConstructedGoldClassicalKeySwitchEntry
variable (ctx : ConstructedGoldClassicalKeySwitchEntry.Context Unit)
example : (OracleProgram.run (afterMonomial ctx (.prior (.prior (.prior (.prior (.profileUnavailable .atomicBytes)))))) (fun _ => 0)).run.2 = [] := rfl
example : (OracleProgram.run (afterMonomial ctx (.prior (.prior (.prior (.prior (.profileUnavailable .atomicBytes)))))) (fun _ => 0)).run.1 =
    .prior (.prior (.prior (.prior (.prior (.profileUnavailable .atomicBytes))))) := rfl
end ConstructedGoldClassicalKeySwitchCases
