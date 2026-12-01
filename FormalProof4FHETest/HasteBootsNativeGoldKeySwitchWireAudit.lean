module
import all FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit
import all FormalProof4FHETest.HasteBootsNativeGoldMonomialWireAudit
import all FormalProof4FHETest.HasteBootsNativeGoldRadixProgramAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.Parameters' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.Parameters

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.Extraction' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.Extraction

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.Proof' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.Proof

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.Input' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.Input

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.decomposition' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.decomposition

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.digits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.digits

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.geometry' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.geometry

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.tasks' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.tasks

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.dimensions' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.dimensions

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.privateCounts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.privateCounts

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.nttCounts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.nttCounts

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.sources' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.sources

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.evaluations' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.evaluations

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.nttItems' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.nttItems

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.productShape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.productShape

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.productSources' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.productSources

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.digits_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.digits_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.privateCounts_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.privateCounts_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.nttCounts_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.nttCounts_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.productShape_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.productShape_count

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.digits
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.decomposition,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.count]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.nttItems
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.sources,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.evaluations]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.productShape
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.checked,
     ``FormalProof4FHE.HasteBoots.NativeGoldArithmetic.neg]

namespace NativeGoldKeySwitchCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases
open NativeGoldKeySwitchWire
private def parameters : NativeGoldKeySwitchWire.Parameters := fun i => pp ⟨11+i.val,by have := i.isLt; omega⟩
private def proof : NativeGoldKeySwitchWire.Proof :=
  ⟨roots 14,roots 14,digest,NativeGoldMonomialCases.single,⟨List.replicate 14 NativeGoldMonomialCases.ntt,by decide⟩,
    ⟨⟨⟨[],by decide⟩,⟨[],by decide⟩⟩,⟨[],by decide⟩,⟨[],by decide⟩⟩,NativeGoldRadixProgramCases.proof,
    ⟨⟨⟨[],by decide⟩,⟨[],by decide⟩⟩,words 4,NativeGoldMonomialCases.single⟩⟩
private def input : NativeGoldKeySwitchWire.Input := ⟨parameters,setup.ks,words 2048,words 728,0,proof⟩
private def tables : NativeGoldBlockCode.Tables := ⟨fun _ => true,fun _ => true,fun _ => some 1⟩
example : (digits input.key.config).map Fin.val = some 13 := by decide +kernel
example : (decomposition input.key.config).map (fun c => (c.bits.val,c.logicalLength.val,c.repetitions.val)) = some (5,2048,1) := by decide +kernel
example : dimensions input 13 = true ∧ privateCounts input 13 = true ∧ nttCounts input 13 = true := by decide +kernel
example : privateCounts {input with proof := {proof with coefficients := roots 13}} 13 = false := by decide +kernel
example : nttCounts {input with proof := {proof with ntt := ⟨[],by decide⟩}} 13 = false := by decide +kernel
example : (nttItems input).length = 14 := by decide +kernel
example : (nttItems input).map (fun i => (i.1.1.parameters.queries.val,i.1.2.parameters.queries.val)) = List.replicate 14 (555,556) := by decide +kernel
example : (productShape input 13).map (fun s => (s.numFactors.val,s.terms.val.length)) = some (27,14) := by decide +kernel
example : (productSources input 13 (NativeGoldPbsParameters.publicSources (parameters 2) input.key.roots)).map
    (fun s => s.val.map (fun o => o.parameters.queries.val)) = some ((List.replicate 13 [556,557]).flatten++[556]) := by decide +kernel
end NativeGoldKeySwitchCases
