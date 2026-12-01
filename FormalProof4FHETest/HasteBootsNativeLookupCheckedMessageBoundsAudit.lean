module
import all FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds.Small' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds.Small

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds.table_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds.table_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds.config_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds.config_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds.request_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds.request_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds.domain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds.domain

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds.packet_domain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds.packet_domain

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
  requires ``FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds.Small
    [``FormalProof4FHE.HasteBoots.NativeLookupRequestWire.Request.config,
     ``FormalProof4FHE.HasteBoots.NativeLookupRequestWire.Request.sourceSlots,
     ``FormalProof4FHE.HasteBoots.NativeLookupRequestWire.Config.table]
  requires ``FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds.table_length
    [``FormalProof4FHE.HasteBoots.CheckedPcsMetadataSize.flatMap_length_le,
     ``FormalProof4FHE.HasteBoots.CheckedPcsMetadataSize.row_length,
     ``FormalProof4FHE.HasteBoots.NativeUsizeMessage.encode_length]
  requires ``FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds.config_length
    [``FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds.table_length,
     ``FormalProof4FHE.HasteBoots.NativeLookupRequestWire.config_encode,
     ``FormalProof4FHE.HasteBoots.NativeUsizeMessage.encode_length]
  requires ``FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds.request_length
    [``FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds.config_length,
     ``FormalProof4FHE.HasteBoots.CheckedPcsMetadataSize.row_length]
  requires ``FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds.domain
    [``FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds.request_length,
     ``FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds.config_length,
     ``FormalProof4FHE.HasteBoots.CheckedPcsMetadataSize.flatMap_length_le,
     ``FormalProof4FHE.HasteBoots.NativeUsizeMessage.encode_length]
  requires ``FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds.packet_domain
    [``FormalProof4FHE.HasteBoots.NativeSharedLookupProofShape.Accepted.multiplicities,
     ``FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds.table_length,
     ``FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.flattened_le_grouped]
  for name in [``FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds.Small,``FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds.table_length,``FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds.config_length,``FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds.request_length,``FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds.domain,``FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds.packet_domain] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.Domain, `FormalProof4FHE.HasteBoots.NativeLookupBodyFraming.Domain, `FormalProof4FHE.HasteBoots.NativeChildParentFraming.PacketDomain, `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.Domain, `FormalProof4FHE.HasteBoots.NativeGoldPcsTranscriptExtension.Domain] do
            unless counts.getD forbidden 0 = 0 do
              throwError "radix parent framing assumes an independent serialized-proof domain"
  for name in [``FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds.Small,``FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds.table_length,``FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds.config_length,``FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds.request_length,``FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds.domain,``FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds.packet_domain] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativePBS.evaluate, `FormalProof4FHE.HasteBoots.NativeKeySwitch.switch, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.of_bytes, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound] do
      unless counts.getD forbidden 0 = 0 do
        throwError "radix framing uses probability assumptions, independent proof domains or obsolete arithmetic"

noncomputable section
namespace LookupCheckedMessageBoundsCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases (pp digest)
private def largest : NativeUsizeMessage.Usize := ⟨2^64-1,by decide⟩
private def row : NativeLookupRequestWire.Row := ⟨[largest,largest,largest,largest],by decide⟩
private def table : NativeLookupRequestWire.Table := ⟨[row,row],by decide⟩
private def maximumConfig : NativeLookupRequestWire.Config := ⟨largest,table,largest⟩
private def maximumRequest : NativeLookupRequestWire.Request := ⟨maximumConfig,⟨[largest,largest,largest,largest],by decide⟩⟩
private def request : NativeLookupRequestWire.Request := ⟨⟨16,table,1⟩,⟨[0,0,0,0],by decide⟩⟩
private def requests : NativePrefixCodec.Vector NativeLookupRequestWire.Request := ⟨[request,request],by decide⟩
private theorem small : NativeLookupCheckedMessageBounds.Small requests := by
  constructor
  · change 2 ≤ 2^21; decide +kernel
  · intro entry member
    have same : entry = request := by simpa only [requests,List.mem_cons,List.not_mem_nil,or_false,or_self] using member
    subst entry
    refine ⟨by change 2 ≤ 2^21; decide +kernel,?_,by change 4 ≤ 4; decide +kernel⟩
    intro item member
    have same : item = row := by simpa only [request,table,List.mem_cons,List.not_mem_nil,or_false,or_self] using member
    subst item
    change 4 ≤ 4; decide +kernel
example : (NativeLookupRequestWire.tableCodec.encode table).length = 75 := by decide +kernel
example : (NativeLookupRequestWire.configCodec.encode maximumConfig).length = 93 := by decide +kernel
example : (NativeLookupRequestWire.requestCodec.encode maximumRequest).length = 130 := by decide +kernel
example : NativeLookupParentFraming.Domain [⟨pp 0,digest⟩] requests := NativeLookupCheckedMessageBounds.domain _ requests small
example : (NativeSharedLookupParent.gather [⟨pp 0,digest⟩] request.toModel.terminal.sourceSlots).map List.length = some 4 := by decide +kernel
private def geometry : NativeSharedLookupPreflight.Output := ⟨(21,4),2,[]⟩
private def packet : NativeLookupMultiplicityWire.Packet := ⟨⟨[⟨[largest,0],by decide⟩,⟨[0,largest],by decide⟩],by decide⟩,by decide⟩
private def proof : NativeSharedLookupProofData.Proof Unit Unit :=
  ⟨packet,⟨[digest,digest],by decide⟩,⟨[],by decide⟩,⟨[⟨[0,0,0,0],by decide⟩],by decide⟩,
    ⟨[fun _ => 0,fun _ => 0],by decide⟩,(),⟨[(),()],by decide⟩⟩
private theorem accepted : NativeSharedLookupProofShape.Accepted [(pp 0).geometry]
    (requests.val.map NativeLookupRequestWire.Request.toModel) geometry proof.helperOpenings.val.length proof.values :=
  NativeSharedLookupProofShape.check_spec _ _ _ _ _ (by decide +kernel)
example : NativeChildParentFraming.PacketDomain proof.multiplicities :=
  NativeLookupCheckedMessageBounds.packet_domain _ requests geometry proof accepted small
private def malformed := {proof with multiplicities :=
  ⟨⟨[⟨[largest,0,0],by decide⟩,⟨[0,largest],by decide⟩],by decide⟩,by decide⟩}
example : NativeSharedLookupProofShape.check [(pp 0).geometry] (requests.val.map NativeLookupRequestWire.Request.toModel)
    geometry malformed.helperOpenings.val.length malformed.values = false := by decide +kernel
private def parent := NativeTranscript.new [] digest
private def world : InputIndexedOracle.World := fun _ => 0
example : NativeTranscriptFraming.Framed (NativeSharedLookupChild.startExecute world parent proof.multiplicities).1.1.parent := by
  exact NativeTranscriptFraming.of_extension (NativeTranscriptFraming.new [] digest (by decide +kernel))
    (NativeChildParentFraming.start_parent world parent proof.multiplicities
      (NativeLookupCheckedMessageBounds.packet_domain _ requests geometry proof accepted small))
example : ((TranscriptFrame.decodeAll (NativeSharedLookupChild.startExecute world parent proof.multiplicities).1.1.parent.input).getD []).length = 8 := by decide +kernel
end LookupCheckedMessageBoundsCases

end
