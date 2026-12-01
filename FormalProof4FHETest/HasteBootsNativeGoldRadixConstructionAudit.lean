module
import all FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit
import all FormalProof4FHETest.HasteBootsNativeGoldRadixBindingAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.power' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.power

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.index' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.index

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.term

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.termsFrom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.termsFrom

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.fieldTerms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.fieldTerms

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.relations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.relations

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.modulusDigit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.modulusDigit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.row' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.row

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.tableRows' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.tableRows

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.comparisonTable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.comparisonTable

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.request' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.request

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.requests' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.requests

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.borrowFrame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.borrowFrame

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.Assembly' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.Assembly

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.assemble' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.assemble

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.power_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.power_value

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.termsFrom_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.termsFrom_value

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.fieldTerms_power' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.fieldTerms_power

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.row_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.row_value

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.tableRows_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.tableRows_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.comparisonTable_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.comparisonTable_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.requests_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.requests_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.assemble_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.assemble_spec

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.relations
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.termsFrom,
     ``FormalProof4FHE.HasteBoots.NativeGoldArithmetic.neg,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.count]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.termsFrom
    [``FormalProof4FHE.HasteBoots.NativeGoldArithmetic.mul,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.index]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.request
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.comparisonTable,
     ``FormalProof4FHE.HasteBoots.NativeTupleLookupConfig.valid,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.index]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.requests
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.request,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.count]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.assemble
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.publicSources,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.borrowFrame]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.termsFrom_value
    [``FormalProof4FHE.HasteBoots.NativeGoldArithmetic.mul_value,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.checked_spec]

namespace NativeGoldRadixConstructionCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases
open NativeGoldRadixCases
open NativeGoldRadixConstruction
example : (relations cfg).map (fun relations => relations.val.map (fun relation => relation.val.map (fun term => (NativeFieldRepresentation.goldCanonical term.1,term.2.val)))) =
    some [[(NativeFields.goldilocksModulus-1,0),(1,1),(256,2),(65536,3),(16777216,4),(4294967296,5),(1099511627776,6),(281474976710656,7),(72057594037927936,8)],[(1,9)],[(1,17)]] := by decide +kernel
example : (List.range 8).map (modulusDigit cfg) = [0,0,0,0,255,255,255,255] := by decide +kernel
example : (comparisonTable cfg 0).map (fun table => (table.val.length,table.val[1]?.map (fun row => row.val.map Fin.val))) = some (512,some [0,1,1]) := by decide +kernel
example : (comparisonTable cfg 7).map (fun table => table.val[511]?.map (fun row => row.val.map Fin.val)) = some (some [255,1,1]) := by decide +kernel
example : comparisonTable cfg 8 = none := by decide +kernel
example : (request cfg 8 0).map (fun request => request.sourceSlots.val.map Fin.val) = some [0,8,9] := by decide +kernel
private def bound : NativeGoldRadixBinding.Bound := ⟨⟨8,21⟩,⟨[],by decide⟩,digest,digest,parent⟩
example : (assemble input bound (roots 9)).map (fun out => (out.linear.val.length,out.registry.val.length)) = some (18,17) := by decide +kernel
example : (assemble input bound (roots 9)).map (fun out => out.linear.val.map (fun source => source.parameters.queries.val)) =
    some ([547]++List.replicate 8 544++List.replicate 9 548) := by decide +kernel
example : (assemble input bound (roots 8)).isNone = true := by decide +kernel
private def zero : NativeLookupRequestWire.Row := ⟨[0,0,0,0],by decide⟩
private def one : NativeLookupRequestWire.Row := ⟨[1,0,0,0],by decide⟩
private def value256 : NativeLookupRequestWire.Row := ⟨[256,0,0,0],by decide⟩
private def linear : NativeGoldLinearWire.Proof := ⟨⟨List.replicate 18 zero,by change 18 < 2^64; decide⟩,⟨[],by decide⟩⟩
private def updated (proof : NativeGoldLinearWire.Proof) (slot : Nat) (row : NativeLookupRequestWire.Row) : NativeGoldLinearWire.Proof :=
  {proof with values := ⟨proof.values.val.set slot row,by simpa only [List.length_set] using proof.values.property⟩}
example : (relations cfg).map (fun relations => NativeGoldLinearWire.check 4 relations linear) = some true := by decide +kernel
example : (relations cfg).map (fun relations => NativeGoldLinearWire.check 4 relations (updated linear 10 one)) = some true := by decide +kernel
example : (relations cfg).map (fun relations => NativeGoldLinearWire.check 4 relations (updated linear 17 one)) = some false := by decide +kernel
example : (relations cfg).map (fun relations => NativeGoldLinearWire.check 4 relations (updated (updated linear 0 value256) 2 one)) = some true := by decide +kernel
end NativeGoldRadixConstructionCases
