module
import all FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.Shape' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.Shape

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.shapeEquiv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.shapeEquiv

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.shapeCodec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.shapeCodec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.construct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.construct

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.coefficientVariables' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.coefficientVariables

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.rowVariables' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.rowVariables

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.dimensions' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.dimensions

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.Proof' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.Proof

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.proofEquiv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.proofEquiv

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.proofCodec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.proofCodec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.valid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.valid

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.payload' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.payload

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.append

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.Bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.Bound

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.binding' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.binding

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.shape_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.shape_prefix

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.proof_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.proof_prefix

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.construct_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.construct_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.binding_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.binding_origin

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.construct
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.checked,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.power]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.binding
    [``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.valid,
     ``FormalProof4FHE.HasteBoots.NativeSharedLookupParent.contexts,
     ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.append]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.payload
    [``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.shapeCodec,
     ``FormalProof4FHE.HasteBoots.NativeLookupRequestWire.rowCodec]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.binding_origin
    [``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.binding]

namespace NativeGoldAccumulatorCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases
open NativeGoldAccumulatorWire
private def shape : Shape := ⟨1024,728,1024⟩
private def tiny : Shape := ⟨4,3,4⟩
private def initial : NativeLookupRequestWire.Row := ⟨[1,2,3,4,5,6,7,8],by decide⟩
private def first : NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored := ⟨{pp 0 with numVariables := 4,width := 2},digest⟩
private def sources : NativePrefixCodec.Vector (NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored) := ⟨List.replicate 7 first,by change 7 < 2^64; decide⟩
private def proof : Proof := ⟨⟨[],by decide⟩,⟨[],by decide⟩⟩
private def matrix (values : List NativeFieldRepresentation.GoldWord) : NativeGoldMatrix.Matrix := ⟨2,values⟩
private def base : List NativeGoldCoefficientsQuery.Pair :=
  [⟨matrix [1,2,3,4],matrix [2,1,0,1]⟩,
   ⟨matrix [1,1,0,1],matrix [1,0,1,1]⟩,
   ⟨matrix [2,0,0,1],matrix [1,2,1,0]⟩,
   ⟨matrix [1,0,0,1],matrix [2,0,0,3]⟩]
private def words : List NativeFieldRepresentation.GoldWord := (List.range 32).map NativePrimeRequest.goldWord
private def table : NativeGoldPackedFold.Table := ⟨4,2,words⟩
example : (construct 1024 728).map (fun s => (s.polynomialSize.val,s.rounds.val,s.paddedRounds.val)) = some (1024,728,1024) := by decide +kernel
example : construct 3 728 = none := by decide +kernel
example : construct 1024 0 = none := by decide +kernel
example : (construct ⟨2^63,by decide⟩ 1).isNone = true := by decide +kernel
example : coefficientVariables shape 4 = some 8 ∧ rowVariables shape = 10 := by decide +kernel
example : (OracleProgram.run (binding parent tiny initial initial sources) world).run.2.length = 7 := by decide +kernel
example : (OracleProgram.run (binding parent tiny initial initial ⟨List.replicate 6 first,by decide⟩) world).run.2 = [] := by decide +kernel
example : (OracleProgram.run (binding parent tiny initial ⟨[1],by decide⟩ sources) world).run.1.isNone = true := by decide +kernel
example : shapeCodec.read (shapeCodec.encode shape ++ [8]) = some (shape,[8]) := shape_prefix _ _
example : proofCodec.read (proofCodec.encode proof ++ [8]) = some (proof,[8]) := proof_prefix _ _
private def productionInitial : NativeLookupRequestWire.Row := ⟨List.replicate 2048 0,by rw [List.length_replicate]; decide⟩
private def productionSources : NativePrefixCodec.Vector (NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored) :=
  ⟨[⟨pp 6,digest⟩,⟨pp 7,digest⟩,⟨pp 8,digest⟩,⟨pp 9,digest⟩,⟨pp 0,digest⟩,⟨pp 3,digest⟩,⟨pp 3,digest⟩],by decide⟩
example : hashInputs (OracleProgram.run (binding parent shape productionInitial productionInitial productionSources) world).run.2 =
  [NativeGoldPbsParameters.contextInput (pp 6),NativeGoldPbsParameters.contextInput (pp 7),NativeGoldPbsParameters.contextInput (pp 8),
   NativeGoldPbsParameters.contextInput (pp 9),NativeGoldPbsParameters.contextInput (pp 0),NativeGoldPbsParameters.contextInput (pp 3),NativeGoldPbsParameters.contextInput (pp 3)] := by decide +kernel
private def lazyInitial : NativeLookupRequestWire.Row := ⟨[⟨NativeFields.goldilocksModulus+1,by decide⟩,2,3,4,5,6,7,8],by decide⟩
private def keys : NativePrefixCodec.Vector NativeCanonicalLookupWire.Source := ⟨List.replicate 7 (digest,digest),by change 7 < 2^64; decide⟩
example : initial.val.map NativeFieldRepresentation.goldCanonical = lazyInitial.val.map NativeFieldRepresentation.goldCanonical := by decide +kernel
example : payload tiny initial initial keys ≠ payload tiny lazyInitial initial keys := by decide +kernel
end NativeGoldAccumulatorCases
