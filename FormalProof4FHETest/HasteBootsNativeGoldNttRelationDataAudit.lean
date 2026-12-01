module
import all FormalProof4FHE.HasteBoots.NativeGoldNttRelationData
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit
import all FormalProof4FHETest.HasteBootsNativeGoldNttRelationWireAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.vector' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.vector

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.dimensions' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.dimensions

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.checkRows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.checkRows

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.check

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.identity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.identity

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.rowPair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.rowPair

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.sourceQuery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.sourceQuery

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.compressedValue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.compressedValue

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.rowPoints' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.rowPoints

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.Obligations' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.Obligations

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.prepare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.prepare

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.vector_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.vector_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.mapM_related' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.mapM_related

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.checkRows_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.checkRows_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.check_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.check_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.rowPoints_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.rowPoints_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.sourceQuery_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.sourceQuery_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.prepare_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.prepare_spec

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.check
    [``FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.dimensions,
     ``FormalProof4FHE.HasteBoots.NativeGoldNtt.forward,
     ``FormalProof4FHE.HasteBoots.NativeFieldRepresentation.goldCanonical]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.sourceQuery
    [``FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.rowPair,
     ``FormalProof4FHE.HasteBoots.NativeGoldPcsWire.fromPairs]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.compressedValue
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedFold.evaluate]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.check_spec
    [``FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.checkRows_spec]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.sourceQuery_spec
    [``FormalProof4FHE.HasteBoots.NativeGoldPcsWire.fromPairs_spec]

namespace NativeGoldNttDataCases
open FormalProof4FHE.HasteBoots
open NativeGoldNttCases
open NativeGoldNttRelationData
example : check tables tiny proof = true := by decide +kernel
example : check {tables with load := fun _ => none} tiny proof = false := by decide +kernel
example : check tables {tiny with width := 4} proof = false := by decide +kernel
example : check tables tiny {proof with evaluations := ⟨[zeros],by decide⟩} = false := by decide +kernel
private def bad : NativeLookupRequestWire.Row := ⟨1::List.replicate 15 0,by decide⟩
example : check tables tiny {proof with evaluations := ⟨[bad,zeros],by decide⟩} = false := by decide +kernel
example : (identity 2 7).map (fun matrix => matrix.values) = some [7,0,0,7] := by decide +kernel
example : (sourceQuery tiny [] [0]).map (fun query => query.models.map (fun pair => (pair.zero.values,pair.one.values))) = some [([1,0,0,1],[0,0,0,0])] := by decide +kernel
example : (rowPoints NativeGoldNttCases.shape (List.replicate 44 0)).map (fun points => (points.length,points.map List.length)) = some (4,[11,11,11,11]) := by decide +kernel
example : rowPoints NativeGoldNttCases.shape (List.replicate 43 0) = none := by decide +kernel
example : rowPoints tiny [] = some [[],[]] := by decide +kernel
private def pair := NativeGoldPackedChallengePair.challengePair [0,1]
example : pair.map (fun pair => (pair.zero.values,pair.one.values)) = some ([1,0,0,0],[0,0,1,0]) := by decide +kernel
private def sequential : NativeLookupRequestWire.Row := ⟨(List.range 16).map NativePrimeRequest.goldWord,by decide⟩
example : (pair.bind (fun pair => compressedValue tiny (List.replicate 3 pair) sequential)).map (fun row => row.val.map NativeFieldRepresentation.goldCanonical) = some [0,8] := by decide +kernel
end NativeGoldNttDataCases
