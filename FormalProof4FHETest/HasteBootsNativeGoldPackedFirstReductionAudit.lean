module
import all FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.sumFrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.sumFrom

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.term

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.lane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.lane

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.initial

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.initialBatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.initialBatch

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.initialBatch_related' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.initialBatch_related

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.initialBatch_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.initialBatch_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.sumFrom_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.sumFrom_value

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.polynomials' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.polynomials

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.mixingValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.mixingValue

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.pointValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.pointValue

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.initial_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.initial_value

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.checked_initial_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.checked_initial_value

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.sumFrom
    [``FormalProof4FHE.HasteBoots.NativeGoldArithmetic.add]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.term
    [``FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.interpolate,
     ``FormalProof4FHE.HasteBoots.NativeGoldArithmetic.mul]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.initial
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.lane,
     ``List.mapM]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.initialBatch
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroWire.Instance.first,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.initial,
     ``List.mapM]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.initialBatch_length
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.initialBatch_related]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.initial_value
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.sumFrom_value,
     ``FormalProof4FHE.HasteBoots.NativeGoldBaseInterpolation.interpolate_complete,
     ``FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights.mapM_project]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.checked_initial_value
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedChecks.first_checked,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedShape.validated_degree,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.initial_value]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldPackedFirstReduction.checked_initial_value] do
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

namespace NativeGoldPackedFirstReductionCases
open FormalProof4FHE.HasteBoots
open NativeGoldPackedFirstReduction
open NativeGoldPackedZeroWire (Row First Proof Instance)
open NativeFieldRepresentation (GoldWord goldValue)
private def firstRow : Row := ⟨[2,3,4,5],by decide⟩
private def secondRow : Row := ⟨[10,20,30,40],by decide⟩
private def first : First := ⟨[firstRow,secondRow],by decide⟩
private def reversed : First := ⟨[secondRow,firstRow],by decide⟩
private def one : Instance := ⟨first,⟨[],by decide⟩⟩
private def two : Instance := ⟨reversed,⟨[],by decide⟩⟩
private def proof : Proof := ⟨[one,two],by decide⟩
private def lazyZero : GoldWord := ⟨NativeFields.goldilocksModulus,by decide⟩
example : initial 2 first [1,2,3,4] [0,1] = some [22,89] := by decide +kernel
example : initial 2 first [1,0,0,1] [0,1] = some [2,20] := by decide +kernel
example : initial 2 first [0,1,1,0] [0,1] = some [10,3] := by decide +kernel
example : initial 2 first [1,2,3] [0,1] = none := by decide +kernel
example : initial 2 ⟨[firstRow],by decide⟩ [1,2,3,4] [0,1] = none := by decide +kernel
example : initial 2 first [1,2,3,4] [0] = none := by decide +kernel
example : initialBatch 2 proof [1,2,3,4] [0,1] = some [[22,89],[14,72]] := by decide +kernel
example : (initial 2 first [lazyZero,1,1,0] [0,1]).map (List.map goldValue) = some [10,3] := by decide +kernel
end NativeGoldPackedFirstReductionCases
