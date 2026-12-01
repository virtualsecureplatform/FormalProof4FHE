module
import all FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.switch' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.switch

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.numerator_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.numerator_fits

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.switches' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.switches

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.Plan' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.Plan

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.plan' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.plan

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.stepped' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.stepped

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.low' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.low

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.lut' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.lut

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.accumulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.accumulate

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.initial

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.Output' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.Output

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.build' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.build

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.switches_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.switches_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.accumulate_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.accumulate_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.accumulate_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.accumulate_total

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.lut_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.lut_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.initial_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.initial_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.build_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.build_spec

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.switch
    [``FormalProof4FHE.HasteBoots.NativeFieldRepresentation.goldCanonical]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.numerator_fits
    [``FormalProof4FHE.HasteBoots.NativeFieldRepresentation.goldCanonical_lt]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.build
    [``FormalProof4FHE.HasteBoots.NativeGoldArithmetic.add,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.plan,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.lut,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.initial]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.initial
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.accumulate,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.switch]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.initial_length
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.accumulate_length,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.checked_spec]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.accumulate
    [``FormalProof4FHE.HasteBoots.NativeGoldArithmetic.add,
     ``FormalProof4FHE.HasteBoots.NativeGoldArithmetic.sub]

namespace NativeGoldPbsPublicInputCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsPublicInputs
example : (switch 0 2048).map Fin.val = some 0 := by decide +kernel
example : (switch ⟨NativeFields.goldilocksModulus/2,by decide⟩ 2048).map Fin.val = some 1024 := by decide +kernel
example : (switch ⟨NativeFields.goldilocksModulus-1,by decide⟩ 2048).map Fin.val = some 0 := by decide +kernel
example : (switch ⟨NativeFields.goldilocksModulus,by decide⟩ 2048).map Fin.val = some 0 := by decide +kernel
example : switch 1 0 = none := by decide +kernel
example : switch 1 ⟨NativeFields.goldilocksModulus,by decide⟩ = none := by decide +kernel
example : stepped 6 8 5 = [6] := by decide +kernel
example : (lut 8 5).map (List.map NativeFieldRepresentation.goldCanonical) = some
    [low.val,0,0,0,0,low.val,NativeFields.goldilocksModulus-low.val,0] := by decide +kernel
example : (lut 1024 0).isNone = true := by decide +kernel
example : (plan 1024 (List.replicate 728 0)).map (fun plan => (plan.n.val,plan.rotations.length,plan.paddedRounds.val)) =
    some (1024,728,1024) := by decide +kernel
example : (plan 1024 []).isNone = true := by decide +kernel
example : (initial [1,2,3,4] 0).map (List.map Fin.val) = some [0,0,0,0,1,2,3,4] := by decide +kernel
end NativeGoldPbsPublicInputCases
