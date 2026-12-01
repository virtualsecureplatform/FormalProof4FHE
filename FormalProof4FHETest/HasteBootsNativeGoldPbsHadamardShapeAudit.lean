module
import all FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardShape
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardShape.pairTerm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardShape.pairTerm

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardShape.outputTerm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardShape.outputTerm

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardShape.build' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardShape.build

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardShape.build_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardShape.build_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardShape.term_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardShape.term_count

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardShape.pair_getter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardShape.pair_getter

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardShape.output_getter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardShape.output_getter

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardShape.indices_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardShape.indices_bound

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardShape.build
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardShape.pairTerm,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardShape.outputTerm,
     ``FormalProof4FHE.HasteBoots.NativeGoldArithmetic.neg]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardShape.indices_bound
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardShape.build_spec]

namespace NativeGoldPbsHadamardShapeCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsHadamardShape
example : (build 19 4 16).map (fun shape => (shape.numFactors.val,shape.terms.val.length)) = some (33,17) := by decide +kernel
example : (build 19 4 16).map (fun shape => shape.terms.val.map (fun term => term.2.val.map Fin.val)) =
    some ((List.ofFn (fun index : Fin 16 => [2*index.val,2*index.val+1])) ++ [[32]]) := by decide +kernel
example : (build 19 4 0).map (fun shape => (shape.numFactors.val,shape.terms.val.map (fun term => term.2.val.map Fin.val))) =
    some (1,[[0]]) := by decide +kernel
example : build 19 4 9223372036854775808 = none := by decide +kernel
example : (NativeGoldArithmetic.neg 1).val = NativeFields.goldilocksModulus-1 := by decide +kernel
example : (build 19 4 16).map NativeGoldPackedShape.roundDegree = some 14 := by decide +kernel
end NativeGoldPbsHadamardShapeCases
