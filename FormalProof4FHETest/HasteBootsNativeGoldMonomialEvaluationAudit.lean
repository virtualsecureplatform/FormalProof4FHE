module
import all FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit
import all FormalProof4FHETest.HasteBootsNativeGoldMonomialWireAudit
import all FormalProof4FHETest.HasteBootsNativeGoldAccumulatorWireAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation.stage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation.stage

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation.coefficientLoop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation.coefficientLoop

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation.row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation.row

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation.rows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation.rows

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation.evaluateRoot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation.evaluateRoot

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation.valid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation.valid

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation.evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation.evaluate

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation.row_padding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation.row_padding

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation.accumulate_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation.accumulate_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation.stage_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation.stage_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation.coefficientLoop_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation.coefficientLoop_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation.row_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation.row_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation.rows_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation.rows_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation.evaluate_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation.evaluate_origin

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation.stage
    [``FormalProof4FHE.HasteBoots.NativeGoldMatrixAccumulate.apply,
     ``FormalProof4FHE.HasteBoots.NativeGoldArithmetic.mul,
     ``FormalProof4FHE.HasteBoots.NativeGoldArithmetic.add]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation.row
    [``FormalProof4FHE.HasteBoots.NativeGoldMonomialPower.power,
     ``FormalProof4FHE.HasteBoots.NativeGoldNtt.reverse,
     ``FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation.coefficientLoop]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation.evaluateRoot
    [``FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation.rows,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedFold.evaluate,
     ``FormalProof4FHE.HasteBoots.NativeGoldMatrixAccumulate.apply]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation.evaluate
    [``FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.variableCount,
     ``FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation.valid,
     ``FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.table,
     ``FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation.evaluateRoot]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation.rows_length
    [``FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation.row_length,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.mapM_related]

namespace NativeGoldMonomialEvaluationCases
open FormalProof4FHE.HasteBoots
open NativeGoldMonomialCases
open NativeGoldAccumulatorCases
open NativeGoldMonomialEvaluation
private def tinyPlan : NativeGoldPbsPublicInputs.Plan := ⟨16,[0,17,31],4⟩
private def root : NativeGoldSolinas.Word := ⟨70368744161280,by decide⟩
private def rootTables : NativeGoldBlockCode.Tables := ⟨fun _ => true,fun _ => true,fun _ => some root⟩
private def query : List NativeGoldCoefficientsQuery.Pair := base ++ [base[0]'(by decide),base[1]'(by decide)]
private def referenceRow (rotation : ℕ) : List NativeFieldRepresentation.GoldWord :=
  (NativeGoldNtt.forward 4 root ((List.range 16).map (fun i => if i = rotation%16 then
    if rotation < 16 then 1 else NativeGoldArithmetic.neg 1 else 0))).getD []
private def reference : NativeGoldPackedFold.Table :=
  let half := referenceRow 0 ++ referenceRow 17 ++ referenceRow 31 ++ List.replicate 16 0
  ⟨6,2,half++half⟩
example : (root.val^16)%NativeFields.goldilocksModulus = NativeFields.goldilocksModulus-1 := by decide +kernel
example : row tinyPlan 2 root query 3 = some [0,0] := by decide +kernel
example : (evaluate rootTables tinyPlan 2 query).map (List.map NativeFieldRepresentation.goldCanonical) =
    (NativeGoldPackedFold.evaluate reference query).map (List.map NativeFieldRepresentation.goldCanonical) := by decide +kernel
example : (evaluate rootTables tinyPlan 2 query.reverse).map (List.map NativeFieldRepresentation.goldCanonical) =
    (NativeGoldPackedFold.evaluate reference query.reverse).map (List.map NativeFieldRepresentation.goldCanonical) := by decide +kernel
example : (evaluate rootTables tinyPlan 2 query).map (List.map NativeFieldRepresentation.goldCanonical) ≠
    (evaluate rootTables tinyPlan 2 query.reverse).map (List.map NativeFieldRepresentation.goldCanonical) := by decide +kernel
example : evaluate rootTables tinyPlan 2 (query.take 3) = none := by decide +kernel
example : evaluate {rootTables with load := fun _ => none} tinyPlan 2 query = none := by decide +kernel
example : evaluate rootTables tinyPlan 2 (⟨⟨3,[]⟩,⟨3,[]⟩⟩::query.drop 1) = none := by decide +kernel
example : evaluate rootTables ⟨1,[1],1⟩ 1 [⟨⟨1,[2]⟩,⟨1,[3]⟩⟩] = some [NativeGoldArithmetic.mul 5 (NativeGoldSolinas.raw root)] := by decide +kernel
example (query : List NativeGoldCoefficientsQuery.Pair) (words : List NativeFieldRepresentation.GoldWord)
    (computed : rows ⟨1024,List.replicate 728 0,1024⟩ 4 1 query = some words) : words.length = 4096 :=
  rows_length _ _ _ _ _ computed
end NativeGoldMonomialEvaluationCases
