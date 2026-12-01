module
import all FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality.blend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality.blend

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality.addVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality.addVector

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality.step

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality.walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality.walk

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality.column' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality.column

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality.columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality.columns

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality.evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality.evaluate

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality.blend_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality.blend_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality.addVector_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality.addVector_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality.step_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality.step_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality.walk_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality.walk_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality.columns_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality.columns_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality.evaluate_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality.evaluate_length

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality.blend
    [``FormalProof4FHE.HasteBoots.NativeGoldArithmetic.sub,
     ``FormalProof4FHE.HasteBoots.NativeGoldArithmetic.mul,
     ``FormalProof4FHE.HasteBoots.NativeGoldArithmetic.add,
     ``List.zip]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality.addVector
    [``FormalProof4FHE.HasteBoots.NativeGoldArithmetic.add]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality.step
    [``FormalProof4FHE.HasteBoots.NativeGoldMatrix.apply,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality.blend]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality.walk
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality.step]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality.columns
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality.column,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality.walk,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality.addVector]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality.evaluate
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality.columns]

namespace NativeGoldPackedPublicEqualityCases
open FormalProof4FHE.HasteBoots
open NativeGoldPackedPublicEquality

private def identity : NativeGoldMatrix.Matrix := ⟨2,[1,0,0,1]⟩
private def zero : NativeGoldMatrix.Matrix := ⟨2,[0,0,0,0]⟩
private def swap : NativeGoldMatrix.Matrix := ⟨2,[0,1,1,0]⟩
private def diagonal : NativeGoldMatrix.Matrix := ⟨2,[1,0,0,2]⟩
private def identityZero : NativeGoldCoefficientsQuery.Pair := ⟨identity,zero⟩
private def swapIdentity : NativeGoldCoefficientsQuery.Pair := ⟨swap,identity⟩
private def diagonalIdentity : NativeGoldCoefficientsQuery.Pair := ⟨diagonal,identity⟩

example : blend 0 [1,2] [3] = [1] := by decide +kernel
example : addVector [1,2] [3] = [4,2] := by decide +kernel
example : evaluate 2 [[],[]] [1,2,3,4] [] = some [3,7] := by decide +kernel
example : evaluate 2 [[0],[1]] [1,2,3,4] [identityZero] = some [1,3] := by decide +kernel
example : evaluate 2 [[0],[1]] [1,2,3,4] [swapIdentity] = some [5,5] := by decide +kernel
example : evaluate 2 [[],[]] [1,2,3,4] [identityZero] = none := by decide +kernel
example : evaluate 2 [[0,0],[0,0]] [1,2,3,4] [diagonalIdentity,swapIdentity] =
    some [14,3] := by decide +kernel
example : evaluate 2 [[0,0],[0,0]] [1,2,3,4] [swapIdentity,diagonalIdentity] =
    some [7,6] := by decide +kernel

end NativeGoldPackedPublicEqualityCases
