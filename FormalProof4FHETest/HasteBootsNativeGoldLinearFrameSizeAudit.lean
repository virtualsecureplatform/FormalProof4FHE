module
import all FormalProof4FHE.HasteBoots.NativeGoldLinearFrameSize
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearFrameSize.keys_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearFrameSize.keys_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearFrameSize.relation_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearFrameSize.relation_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearFrameSize.relations_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearFrameSize.relations_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearFrameSize.payload_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearFrameSize.payload_length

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearFrameSize.keys_length
    [``FormalProof4FHE.HasteBoots.CheckedPcsMetadataSize.flatMap_length_le,
     ``FormalProof4FHE.HasteBoots.NativeUsizeMessage.encode_length]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearFrameSize.relation_length
    [``FormalProof4FHE.HasteBoots.CheckedPcsMetadataSize.flatMap_length_le,
     ``FormalProof4FHE.HasteBoots.NativeUsizeMessage.encode_length]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearFrameSize.relations_length
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearFrameSize.relation_length,
     ``FormalProof4FHE.HasteBoots.CheckedPcsMetadataSize.flatMap_length_le]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearFrameSize.payload_length
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearFrameSize.keys_length,
     ``FormalProof4FHE.HasteBoots.NativeGoldLinearFrameSize.relations_length]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldLinearFrameSize.keys_length,``FormalProof4FHE.HasteBoots.NativeGoldLinearFrameSize.relation_length,``FormalProof4FHE.HasteBoots.NativeGoldLinearFrameSize.relations_length,``FormalProof4FHE.HasteBoots.NativeGoldLinearFrameSize.payload_length] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.Domain, `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.Domain, `FormalProof4FHE.HasteBoots.NativeGoldPcsTranscriptExtension.Domain] do
            unless counts.getD forbidden 0 = 0 do
              throwError "linear framing assumes an independent serialized-proof domain"
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldLinearFrameSize.keys_length,``FormalProof4FHE.HasteBoots.NativeGoldLinearFrameSize.relation_length,``FormalProof4FHE.HasteBoots.NativeGoldLinearFrameSize.relations_length,``FormalProof4FHE.HasteBoots.NativeGoldLinearFrameSize.payload_length] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativePBS.evaluate, `FormalProof4FHE.HasteBoots.NativeKeySwitch.switch, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.of_bytes, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound] do
      unless counts.getD forbidden 0 = 0 do
        throwError "linear framing uses probability assumptions, independent proof domains or obsolete arithmetic"

noncomputable section
namespace LinearFrameSizeCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases (digest)
private def largest : NativeUsizeMessage.Usize := ⟨2^64-1,by decide⟩
private def maximum : NativeGoldLinearWire.Relation := ⟨[(largest,largest)],by decide⟩
private def raw : NativeGoldLinearWire.Relation := ⟨[(⟨NativeFields.goldilocksModulus,by decide⟩,0)],by decide⟩
private def zero : NativeGoldLinearWire.Relation := ⟨[(0,0)],by decide⟩
private def aliases : NativePrefixCodec.Vector NativeCanonicalLookupWire.Source := ⟨[(digest,digest),(digest,digest)],by decide⟩
example : (NativeGoldLinearWire.relationCodec.encode maximum).length = 19 := by decide +kernel
example : ((NativePrefixCodec.vector (NativePrefixCodec.product NativeByteCodec.digest NativeByteCodec.digest)).encode aliases).length = 257 := by decide +kernel
example : (NativeGoldLinearWire.relationCodec.encode raw).length = (NativeGoldLinearWire.relationCodec.encode zero).length+8 := by decide +kernel
example : (NativeGoldLinearWire.relationCodec.encode raw).length ≤ 27 := NativeGoldLinearFrameSize.relation_length raw
example : (NativeGoldLinearWire.payload aliases ⟨[maximum,raw,zero],by decide⟩).length ≤ 355 := by
  have size := NativeGoldLinearFrameSize.payload_length aliases ⟨[maximum,raw,zero],by decide⟩ 1 (by
    intro relation member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with same | same | same <;> subst relation <;> change 1 ≤ 1 <;> exact Nat.le_refl _)
  exact size
end LinearFrameSizeCases

end
