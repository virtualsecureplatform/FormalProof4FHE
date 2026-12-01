module
import all FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit
import all FormalProof4FHETest.HasteBootsNativeGoldKeySwitchPrefixAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.Context' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.Context

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.Product' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.Product

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.Product.outcome' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.Product.outcome

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.radixContext' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.radixContext

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.Reached' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.Reached

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.extractionContext' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.extractionContext

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.afterRadix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.afterRadix

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.afterPrefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.afterPrefix

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.program

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.radixContext_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.radixContext_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.afterRadix_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.afterRadix_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.afterPrefix_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.afterPrefix_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.Origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.Origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.program_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.program_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.afterRadix_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.afterRadix_run

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.program_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.program_observations

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.initialized

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.initialized_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.initialized_product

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.program
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.program,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.afterPrefix]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.afterPrefix
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.radixContext,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.program]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.afterRadix
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.completion,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.program]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.radixContext
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.decomposition,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.sources,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.vector]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.initialized,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.initialized]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.initialized_product
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted.source_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted.opening_count,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted.algebra_contract,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.productShape_count]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.program_observations
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.afterRadix_run]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.initialized,``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.initialized_product] do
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

namespace NativeGoldKeySwitchProgramCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases
open NativeGoldKeySwitchPrefixCases
private def ctx : NativeGoldKeySwitchProgram.Context := ⟨NativeGoldKeySwitchPrefixCases.ctx,0,0,0⟩
example : (match (OracleProgram.run (NativeGoldKeySwitchProgram.program ctx single batch ()) world).run.1 with
    | .front (.input _ _ (.sampling _ _)) => true | _ => false) = true := by decide +kernel
example : (OracleProgram.run (NativeGoldKeySwitchProgram.program ctx single batch ()) world).run.2.length = 15 := by decide +kernel
end NativeGoldKeySwitchProgramCases
