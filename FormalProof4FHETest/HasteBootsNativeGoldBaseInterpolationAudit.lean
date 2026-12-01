module
import all FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.equal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.equal

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.divide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.divide

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.arithmetic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.arithmetic

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.interpolate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.interpolate

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.equal_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.equal_value

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.divide_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.divide_value

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.arithmetic_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.arithmetic_hom

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.interpolate_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.interpolate_value

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.polynomial

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.nodes_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.nodes_nonzero

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.polynomial_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.polynomial_degree

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.polynomial_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.polynomial_node

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.interpolate_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.interpolate_polynomial

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.interpolate_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.interpolate_complete

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.interpolate_zero_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.interpolate_zero_node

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
  | _ => throwError "packed native declaration has no inspectable body"

private def requires (name : Name) (dependencies : List Name) : CommandElabM Unit := do
  let mut counts := constants (← body name)
  let mut pending := counts.toList.map Prod.fst
  let mut visited : List Name := []
  while !pending.isEmpty do
    let some helper := pending.head? | break
    pending := pending.tail!
    if name.isPrefixOf helper && helper != name && !visited.contains helper then
      visited := helper :: visited
      let added := constants (← body helper)
      for (dependency, count) in added.toList do
        counts := counts.insert dependency (counts.getD dependency 0 + count)
        pending := dependency :: pending
  for dependency in dependencies do
    unless counts.getD dependency 0 > 0 do
      throwError "{name} must derive its result through {dependency}"

run_cmd do
  requires ``FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.interpolate
    [``FormalProof4FHE.HasteBoots.NativeInterpolationCore.interpolate,
     ``FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.arithmetic]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.divide
    [``FormalProof4FHE.HasteBoots.NativeGoldInverse.tryInverse,
     ``FormalProof4FHE.HasteBoots.NativeGoldArithmetic.mul]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.interpolate_value
    [``FormalProof4FHE.HasteBoots.NativeInterpolationCore.interpolate_map,
     ``FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.arithmetic_hom]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.interpolate_polynomial
    [``FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.interpolate_value,
     ``FormalProof4FHE.HasteBoots.NativeInterpolationPolynomial.interpolate_value]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.interpolate_complete
    [``FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.interpolate_polynomial]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.interpolate_polynomial, ``FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.interpolate_complete] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial,`FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target,
              `FormalProof4FHE.HasteBoots.NativeGoldBatchCalibration.Matches] do
            unless counts.getD forbidden 0 = 0 do
              throwError "packed native boundary assumes an independent polynomial or security certificate"

namespace NativeGoldBaseInterpolationCases
open FormalProof4FHE.HasteBoots
open NativeGoldBaseInterpolation
open NativeFieldRepresentation (GoldWord)
private def lazyZero : GoldWord := ⟨NativeFields.goldilocksModulus,by decide⟩
example : equal lazyZero 0 = true := by decide +kernel
example : divide 1 lazyZero = none := by decide +kernel
example : interpolate [7,9] lazyZero = some 7 := by decide +kernel
example : interpolate [] 3 = none := by decide +kernel
end NativeGoldBaseInterpolationCases
