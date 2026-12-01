module
import all FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.Shape' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.Shape

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.shapeEquiv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.shapeEquiv

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.shapeCodec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.shapeCodec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.log

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.powerOfTwo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.powerOfTwo

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.coefficientVariables' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.coefficientVariables

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.rowVariables' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.rowVariables

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.validate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.validate

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.construct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.construct

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.Proof' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.Proof

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.proofEquiv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.proofEquiv

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.proofCodec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.proofCodec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.payload' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.payload

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.append

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.folded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.folded

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.Bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.Bound

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.binding' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.binding

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.shape_encode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.shape_encode

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.proof_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.proof_prefix

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.shape_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.shape_prefix

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.construct_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.construct_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.binding_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.binding_origin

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.binding
    [``FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.validate,
     ``FormalProof4FHE.HasteBoots.NativeBrakedownContext.context,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.append]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.payload
    [``FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.shapeCodec,
     ``FormalProof4FHE.HasteBoots.NativeFieldWire.gold,
     ``FormalProof4FHE.HasteBoots.NativeByteCodec.bytes]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.folded
    [``FormalProof4FHE.HasteBoots.NativeLookupRequestWire.tableCodec]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.binding_origin
    [``FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.binding]

namespace NativeGoldNttCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases
open NativeGoldNttRelationWire
private def shape : Shape := ⟨1024,4,2048⟩
private def tiny : Shape := ⟨16,2,1⟩
private def tables : NativeGoldBlockCode.Tables := ⟨fun _ => true,fun _ => true,fun _ => some 1⟩
private def opening : NativeGoldBatchOpening.Opening := ⟨⟨[],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩⟩
private def zeros : NativeLookupRequestWire.Row := ⟨List.replicate 16 0,by decide⟩
private def rawZeros : NativeLookupRequestWire.Row := ⟨List.replicate 16 ⟨NativeFields.goldilocksModulus,by decide⟩,by decide⟩
private def rows (row : NativeLookupRequestWire.Row) : NativeLookupRequestWire.Table := ⟨[row,row],by change 2 < 2^64; decide⟩
private def proof : Proof := ⟨rows zeros,rows rawZeros,opening,opening⟩
private def co : NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored := ⟨pp 0,digest⟩
private def ev : NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored := ⟨pp 1,digest⟩
example : (co.parameters.queries.val,ev.parameters.queries.val) = (544,545) := by decide +kernel
example : co.root = ev.root := rfl
example : (construct tables (pp 0) 1024).map (fun s => (s.polynomialSize.val,s.width.val,s.numPolynomials.val)) = some (1024,4,2048) := by decide +kernel
example : construct {tables with generate := fun _ => false} (pp 0) 1024 = none := by decide +kernel
example : construct {tables with initTable := fun _ => false} (pp 0) 1024 = none := by decide +kernel
example : construct tables (pp 0) 1000 = none := by decide +kernel
example : construct tables (pp 5) 1024 = none := by decide +kernel
example : (rowVariables shape,coefficientVariables shape) = (11,8) := by decide +kernel
example : validate shape (pp 0) = true ∧ validate shape (pp 1) = true ∧ validate shape (pp 11) = false := by decide +kernel
example : (OracleProgram.run (binding tables parent shape co ev) world).run.2.length = 2 := by decide +kernel
example : hashInputs (OracleProgram.run (binding tables parent shape co ev) world).run.2 = [NativeGoldPbsParameters.contextInput co.parameters,NativeGoldPbsParameters.contextInput ev.parameters] := by decide +kernel
example : proofCodec.read (proofCodec.encode proof ++ [9]) = some (proof,[9]) := proof_prefix _ _
example : (folded parent proof).input ≠ (folded parent {proof with evaluations := rows zeros}).input := by decide +kernel
end NativeGoldNttCases
