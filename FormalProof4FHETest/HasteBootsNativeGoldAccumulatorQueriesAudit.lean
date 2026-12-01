module
import all FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit
import all FormalProof4FHETest.HasteBootsNativeGoldAccumulatorWireAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.zero

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.identity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.identity

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.selector' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.selector

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.matrixAdd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.matrixAdd

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.replace' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.replace

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.selectors' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.selectors

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.selectBits' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.selectBits

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.selectRow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.selectRow

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.carries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.carries

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.shiftQueries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.shiftQueries

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.halfQuery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.halfQuery

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.families' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.families

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.packFamily' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.packFamily

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.packed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.packed

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.replace_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.replace_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.selectors_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.selectors_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.selectBits_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.selectBits_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.selectRow_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.selectRow_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.carries_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.carries_count

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.shiftQueries_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.shiftQueries_count

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.families_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.families_counts

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.packFamily_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.packFamily_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.packed_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.packed_spec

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.carries
    [``FormalProof4FHE.HasteBoots.NativeGoldMatrixProduct.mul,
     ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.selectors,
     ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.selector,
     ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.replace]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.shiftQueries
    [``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.carries,
     ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.selectors,
     ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.selector]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.halfQuery
    [``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.matrixAdd,
     ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.selector,
     ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.replace]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.families
    [``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.selectRow,
     ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.shiftQueries,
     ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.halfQuery]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.families_counts
    [``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.shiftQueries_count]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.packed_spec
    [``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.packFamily_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.mapM_related]

namespace NativeGoldAccumulatorQueryCases
open FormalProof4FHE.HasteBoots
open NativeGoldAccumulatorCases
open NativeGoldAccumulatorQueries
private def productBase : List NativeGoldCoefficientsQuery.Pair := List.replicate 19
  ⟨NativeGoldMatrixWeights.identity 4,NativeGoldMatrixWeights.identity 4⟩
example : (families shape 4 productBase).map (List.map List.length) = some [13,1,3,2,1,1,1] := by decide +kernel
example : (families tiny 2 base).map (List.map List.length) = some [5,1,3,2,1,1,1] := by decide +kernel
example : (shiftQueries tiny 2 base).map (List.map List.length) = some [4,4,4] := by decide +kernel
example : (shiftQueries ⟨4,1,1⟩ 2 [base[0]'(by decide),base[3]'(by decide)]).map List.length = some 1 := by decide +kernel
example : (replace base 4 (base[0]'(by decide))).isNone = true := by decide +kernel
private def rotated : NativeGoldPackedFold.Table := ⟨4,2,
  (List.range 2).flatMap (fun half => (List.range 4).flatMap (fun row => (words.drop ((half*4+(row+1)%4)*4)).take 4))⟩
private def shiftedSum : Option (List Nat) :=
  (shiftQueries tiny 2 base).bind (fun queries => (queries.mapM (NativeGoldPackedFold.evaluate table)).bind (fun values =>
    (List.range 2).mapM (fun lane => (values.mapM (fun value => value[lane]?)).map (fun terms =>
      NativeFieldRepresentation.goldCanonical (terms.foldl NativeGoldArithmetic.add 0)))))
example : shiftedSum = (NativeGoldPackedFold.evaluate rotated base).map (List.map NativeFieldRepresentation.goldCanonical) := by decide +kernel
private def selected : NativeGoldPackedFold.Table := ⟨2,2,
  (List.range 2).flatMap (fun half => (words.drop ((half*4+2)*4)).take 4)⟩
example : ((selectRow tiny 2 base 2).bind (NativeGoldPackedFold.evaluate table)).map (List.map NativeFieldRepresentation.goldCanonical) =
  (NativeGoldPackedFold.evaluate selected [base[0]'(by decide),base[3]'(by decide)]).map (List.map NativeFieldRepresentation.goldCanonical) := by decide +kernel
private def duplicated : NativeGoldPackedFold.Table := ⟨4,2,words.take 16++words.take 16⟩
example : ((halfQuery 2 base false).bind (NativeGoldPackedFold.evaluate table)).map (List.map NativeFieldRepresentation.goldCanonical) =
  (NativeGoldPackedFold.evaluate duplicated base).map (List.map NativeFieldRepresentation.goldCanonical) := by decide +kernel
example : (NativeGoldMatrixProduct.mul (matrix [1,1,0,1]) (matrix [1,0,1,1])).map (fun m => m.values) ≠
  (NativeGoldMatrixProduct.mul (matrix [1,0,1,1]) (matrix [1,1,0,1])).map (fun m => m.values) := by decide +kernel
end NativeGoldAccumulatorQueryCases
