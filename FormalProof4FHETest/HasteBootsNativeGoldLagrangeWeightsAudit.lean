module
import all FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.scan

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.products' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.products

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.coefficient

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.weights

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.scan_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.scan_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.products_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.products_value

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.denominator_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.denominator_nonzero

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.coefficient_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.coefficient_value

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.mapM_project' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.mapM_project

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.weights_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.weights_value

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.weights_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.weights_complete

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.weights_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.weights_length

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

/-- Inspect generated recursion, private algebra helpers and proof fields. -/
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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.scan
    [``FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.equal,
     ``FormalProof4FHE.HasteBoots.NativeGoldArithmetic.add]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.products
    [``List.foldl,
     ``FormalProof4FHE.HasteBoots.NativeGoldArithmetic.mul,
     ``FormalProof4FHE.HasteBoots.NativeGoldArithmetic.sub]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.coefficient
    [``FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.products,
     ``FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.divide]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.weights
    [``FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.scan,
     ``FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.coefficient]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.coefficient_value
    [``FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.divide_value,
     ``FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.products_value,
     ``FormalProof4FHE.HasteBoots.NativePackedInterpolation.basis_eval]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.weights_value
    [``FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.scan_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.coefficient_value,
     ``FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.mapM_project]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.weights_complete
    [``FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.weights_value]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.weights_value, ``FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.weights_complete] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial,`FormalProof4FHE.HasteBoots.NativeGoldPackedMeaning.pairValue,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target,
              `FormalProof4FHE.HasteBoots.NativeGoldBatchCalibration.Matches] do
            unless counts.getD forbidden 0 = 0 do
              throwError "native packed endpoint assumes a polynomial, semantic pair equality or security admission"

namespace NativeGoldLagrangeWeightsCases
open FormalProof4FHE.HasteBoots
open NativeGoldLagrangeWeights
open NativeFieldRepresentation (GoldWord goldValue)
private def lazyZero : GoldWord := ⟨NativeFields.goldilocksModulus,by decide⟩
example : weights 0 7 = some [] := by decide +kernel
example : weights 4 0 = some [1,0,0,0] := by decide +kernel
example : weights 4 3 = some [0,0,0,1] := by decide +kernel
example : weights 4 lazyZero = some [1,0,0,0] := by decide +kernel
example : scan 3 2 2 2 [0,1] = .hit 3 := by decide +kernel
example : scan 7 4 0 0 [] = .offNodes [0,1,2,3] := by decide +kernel
example : scan 7 2 0 lazyZero [] = .offNodes [lazyZero,⟨NativeFields.goldilocksModulus+1,by decide⟩] := by decide +kernel
example (point : GoldWord) : (weights 1 point).map (List.map goldValue) = some [1] := by
  rw [weights_value 1 (by decide)]
  simp [List.ofFn_succ,Lagrange.basis]
example : (weights 2 2).map (List.map goldValue) = some [-1,2] := by
  rw [weights_value 2 (by decide)]
  have nodes : (Finset.univ : Finset (Fin 2)) = {0,1} := by decide
  norm_num [List.ofFn_succ,Lagrange.basis,Lagrange.basisDivisor,NativePackedInterpolation.consecutive,nodes,goldValue]
  rw [show ({0,1} : Finset (Fin 2)).erase 1 = {0} from by decide]
  norm_num
end NativeGoldLagrangeWeightsCases
