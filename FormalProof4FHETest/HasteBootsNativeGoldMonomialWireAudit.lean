module
import all FormalProof4FHE.HasteBoots.NativeGoldMonomialWire
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.variableCount' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.variableCount

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.table' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.table

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.planBytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.planBytes

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.Proof' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.Proof

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.counts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.counts

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.productShape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.productShape

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.bindRoots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.bindRoots

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.valid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.valid

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.append

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.Bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.Bound

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.binding' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.binding

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.table_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.table_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.counts_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.counts_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.binding_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.binding_origin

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.binding
    [``FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.variableCount,
     ``FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.valid,
     ``FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.table,
     ``FormalProof4FHE.HasteBoots.NativeSharedLookupParent.contexts,
     ``FormalProof4FHE.HasteBoots.NativeBrakedownContext.context,
     ``FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.planBytes,
     ``FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.append]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.table
    [``FormalProof4FHE.HasteBoots.NativeGoldBlockCode.Tables.generate,
     ``FormalProof4FHE.HasteBoots.NativeGoldBlockCode.Tables.initTable,
     ``FormalProof4FHE.HasteBoots.NativeGoldBlockCode.Tables.load]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.binding_origin
    [``FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.binding]

namespace NativeGoldMonomialCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases
open NativeGoldMonomialWire
private def tables : NativeGoldBlockCode.Tables := ⟨fun _ => true,fun _ => true,fun _ => some 1⟩
private def plan : NativeGoldPbsPublicInputs.Plan := ⟨1024,[0,1,1024,2047],1024⟩
private def coefficients : NativePrefixCodec.Vector (NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored) :=
  ⟨[⟨pp 6,digest⟩,⟨pp 7,digest⟩],by decide⟩
private def batch : NativeGoldBatchOpening.Opening := ⟨⟨[],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩⟩
private def ntt : NativeGoldNttRelationWire.Proof := ⟨⟨[],by decide⟩,⟨[],by decide⟩,batch,batch⟩
private def single : NativeGoldPcsOpening.Opening := ⟨⟨[],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩⟩
private def proof : Proof := ⟨roots 2,⟨[ntt,ntt],by decide⟩,⟨⟨[],by decide⟩,⟨[],by decide⟩⟩,⟨[words 4,words 4],by decide⟩,⟨[single,single],by decide⟩⟩
example : variableCount plan 4 = some 19 := by decide +kernel
example : variableCount plan 3 = none ∧ variableCount plan 2048 = none := by decide +kernel
example : counts (pp 10) proof = true := by decide +kernel
example : counts (pp 10) {proof with values := ⟨[words 4,words 3],by decide⟩} = false := by decide +kernel
example : counts (pp 10) {proof with evaluations := roots 1} = false := by decide +kernel
example : table {tables with generate := fun _ => false} 1024 = none ∧ table {tables with initTable := fun _ => false} 1024 = none ∧
    table {tables with load := fun _ => none} 1024 = none := by decide +kernel
example : (OracleProgram.run (binding tables parent plan (pp 10) coefficients) world).run.2.length = 3 := by decide +kernel
example : hashInputs (OracleProgram.run (binding tables parent plan (pp 10) coefficients) world).run.2 =
    [NativeGoldPbsParameters.contextInput (pp 6),NativeGoldPbsParameters.contextInput (pp 7),NativeGoldPbsParameters.contextInput (pp 10)] := by decide +kernel
example : (OracleProgram.run (binding tables parent plan (pp 10) ⟨[],by decide⟩) world).run.2 = [] := rfl
example : (OracleProgram.run (binding tables parent plan (pp 11) coefficients) world).run.2 = [] := by decide +kernel
example : (productShape (pp 10)).terms.val.map (fun t => t.2.val.map Fin.val) = [[0,1],[2]] := rfl
example : (pp 6).queries ≠ (pp 7).queries ∧ (pp 7).queries ≠ (pp 10).queries := by decide +kernel
example : planBytes plan = some [251,0,4,4,0,1,251,0,4,251,255,7,251,0,4] := by decide +kernel
example : (OracleProgram.run (binding {tables with load := fun _ => none} parent plan (pp 10) coefficients) world).run.2 = [] := by decide +kernel
end NativeGoldMonomialCases
