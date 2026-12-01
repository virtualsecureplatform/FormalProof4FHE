module
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContract
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContract.goldShape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContract.goldShape

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContract.gold_shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContract.gold_shape

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContract.gold_degrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContract.gold_degrees

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContract.gold_expression' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContract.gold_expression

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContract.shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContract.shape

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContract.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContract.initialized

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContract.initialized_equation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContract.initialized_equation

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
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContract.shape
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext.construct_spec,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContext.digits_eight,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContract.gold_shape]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContract.initialized
    [``FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContract.shape,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationPolynomialContract.native_metadata,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationPolynomialContract.terminal,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContract.gold_degrees]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContract.initialized_equation
    [``FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContract.shape,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationPolynomialContract.terminal,
     ``FormalProof4FHE.HasteBoots.PackedZeroTerminal.check_iff,
     ``FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContract.gold_expression]
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContract.initialized,``FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContract.initialized_equation] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial, `MvPolynomial,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroProgress.Valid,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.Contract,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Trace,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized PBS gate assumes an independent schema, geometry, draw, authentication or security certificate"
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativeGoldPackedZeroVerifier.execute,
        `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.returned] do
      unless counts.getD forbidden 0 = 0 do
        throwError "single PBS gate uses an initialized batch execution endpoint"

namespace ConstructedGoldPbsHadamardContractCases
open FormalProof4FHE.HasteBoots
open ConstructedGoldPbsHadamardContract
example : NativeGoldPackedShape.admissible goldShape = true := by decide +kernel
example : (NativeGoldPackedZeroPreflight.metadata goldShape).map
    (fun info => (info.degree,info.tailDegree,info.reduced.numFactors.val,info.reduced.numVariables.val)) =
    some (14,21,34,18) := by decide +kernel
private def factors : List NativeGoldPackedZeroWire.Row :=
  List.ofFn (fun factor : Fin 33 => ⟨List.replicate 4 ⟨factor.val,by have := factor.isLt; omega⟩,
    by change 4 < 2^64; decide⟩)
example : (NativeGoldPackedExpression.evaluate goldShape factors).map (List.map Fin.val) = some (List.replicate 4 (NativeFields.goldilocksModulus+5168)) := by decide +kernel
private def exactFactors : List NativeGoldPackedZeroWire.Row :=
  factors.take 32 ++ [⟨[5200,5200,5200,5200],by decide⟩]
example : (NativeGoldPackedExpression.evaluate goldShape exactFactors).map (List.map Fin.val) = some (List.replicate 4 NativeFields.goldilocksModulus) := by decide +kernel
example : (NativeGoldPackedExpression.evaluate goldShape factors).map (List.map NativeFieldRepresentation.goldCanonical) =
    some [5168,5168,5168,5168] := by decide +kernel
example : (NativeGoldPackedExpression.evaluate goldShape exactFactors).map (List.map NativeFieldRepresentation.goldCanonical) =
    some [0,0,0,0] := by decide +kernel
example : NativeGoldPackedExpression.evaluate goldShape (factors.take 32) = none := by decide +kernel
example : NativeGoldPackedExpression.evaluate goldShape [⟨[0],by decide⟩] = none := by decide +kernel
end ConstructedGoldPbsHadamardContractCases
