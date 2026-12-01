module
public import FormalProof4FHE.HasteBoots.NativeLookupBodyFraming
public import FormalProof4FHE.HasteBoots.SharedProofSerializationDomain
public import FormalProof4FHE.HasteBoots.CheckedPcsMetadataSize
@[expose] public section

/-! Raw request and multiplicity frame bounds from original typed request
sizes and the actual launch shape check. No full-proof byte domain is used. -/
namespace FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds
open NativeLookupRequestWire (Row Table Request)
open NativePrefixCodec (Vector)

def Small (requests : Vector Request) : Prop :=
  requests.val.length ≤ 2^21 ∧ ∀ request ∈ requests.val,
    request.config.table.val.length ≤ 2^21 ∧
    (∀ row ∈ request.config.table.val, row.val.length ≤ 4) ∧ request.sourceSlots.val.length ≤ 4

theorem table_length (table : Table) (width : ℕ) (sizes : ∀ row ∈ table.val, row.val.length ≤ width) :
    (NativeLookupRequestWire.tableCodec.encode table).length ≤ 9+(9+9*width)*table.val.length := by
  have body := CheckedPcsMetadataSize.flatMap_length_le NativeLookupRequestWire.rowCodec.encode table.val (9+9*width) (by
    intro row member
    have size := CheckedPcsMetadataSize.row_length row
    have widthAt := sizes row member
    omega)
  have header := NativeUsizeMessage.encode_length (⟨table.val.length,table.property⟩ : NativeUsizeMessage.Usize)
  change (NativeUsizeMessage.encode ⟨table.val.length,table.property⟩ ++ table.val.flatMap NativeLookupRequestWire.rowCodec.encode).length ≤ _
  rw [List.length_append]
  omega

theorem config_length (config : NativeLookupRequestWire.Config)
    (rows : config.table.val.length ≤ 2^21) (width : ∀ row ∈ config.table.val, row.val.length ≤ 4) :
    (NativeLookupRequestWire.configCodec.encode config).length ≤ 27+45*2^21 := by
  have table := table_length config.table 4 width
  have logical := NativeUsizeMessage.encode_length config.logicalLength
  have repetitions := NativeUsizeMessage.encode_length config.repetitions
  rw [NativeLookupRequestWire.config_encode]
  simp only [List.length_append]
  omega

theorem request_length (request : Request)
    (rows : request.config.table.val.length ≤ 2^21) (width : ∀ row ∈ request.config.table.val, row.val.length ≤ 4)
    (slots : request.sourceSlots.val.length ≤ 4) :
    (NativeLookupRequestWire.requestCodec.encode request).length ≤ 72+45*2^21 := by
  have config := config_length request.config rows width
  have sources := CheckedPcsMetadataSize.row_length request.sourceSlots
  change (NativeLookupRequestWire.configCodec.encode request.config ++ NativeLookupRequestWire.rowCodec.encode request.sourceSlots).length ≤ _
  rw [List.length_append]
  omega

private theorem gather_length {C : Type} (registry : List (NativeSharedLookupParent.Oracle C)) (slots : List ℕ)
    (selected : List (NativeSharedLookupParent.Oracle C)) (computed : NativeSharedLookupParent.gather registry slots = some selected) :
    selected.length = slots.length := by
  induction slots generalizing selected with
  | nil => cases Option.some.inj computed; rfl
  | cons slot rest ih =>
      obtain ⟨source,_,later⟩ := Option.bind_eq_some_iff.mp computed
      obtain ⟨tail,tailAt,same⟩ := Option.map_eq_some_iff.mp later
      cases same
      rw [List.length_cons,ih _ tailAt,List.length_cons]

theorem domain {C : Type} (registry : List (NativeSharedLookupParent.Oracle C)) (requests : Vector Request)
    (small : Small requests) : NativeLookupParentFraming.Domain registry requests := by
  have body := CheckedPcsMetadataSize.flatMap_length_le NativeLookupRequestWire.requestCodec.encode requests.val (72+45*2^21) (by
    intro request member
    have sizes := small.2 request member
    exact request_length request sizes.1 sizes.2.1 sizes.2.2)
  have header := NativeUsizeMessage.encode_length (⟨requests.val.length,requests.property⟩ : NativeUsizeMessage.Usize)
  constructor
  · apply lt_of_le_of_lt (show (NativeLookupRequestWire.requestsCodec.encode requests).length ≤ 9+(72+45*2^21)*2^21 from ?_)
      (by decide +kernel : 9+(72+45*2^21)*2^21 < TranscriptFrame.lengthLimit)
    have count := Nat.mul_le_mul_left (72+45*2^21) small.1
    change (NativeUsizeMessage.encode ⟨requests.val.length,requests.property⟩ ++ requests.val.flatMap NativeLookupRequestWire.requestCodec.encode).length ≤ _
    rw [List.length_append]
    omega
  · intro request member selected gathered
    have sizes := small.2 request member
    have config := config_length request.config sizes.1 sizes.2.1
    have count := gather_length registry request.toModel.terminal.sourceSlots selected gathered
    have slots : selected.length ≤ 4 := by
      rw [count]
      change (request.sourceSlots.val.map Fin.val).length ≤ 4
      simpa only [List.length_map] using sizes.2.2
    change (NativeLookupRequestWire.configCodec.encode request.config).length+65+(9+128*selected.length) < _
    exact lt_of_le_of_lt (show (NativeLookupRequestWire.configCodec.encode request.config).length+65+(9+128*selected.length) ≤ 613+45*2^21 by omega)
      (by decide +kernel : 613+45*2^21 < TranscriptFrame.lengthLimit)

private theorem multiplicity_lengths (counts : List (List NativeFieldRepresentation.GoldWord))
    (requests : List NativeSharedLookupStatement.Request)
    (related : List.Forall₂ (fun values request => values.length = request.table.length) counts requests)
    (sizes : ∀ request ∈ requests, request.table.length ≤ 2^21) : ∀ values ∈ counts, values.length ≤ 2^21 := by
  induction related with
  | nil => simp
  | @cons values request counts requests same tail ih =>
      intro row member
      rcases List.mem_cons.mp member with head | later
      · subst row; rw [same]; exact sizes request List.mem_cons_self
      · exact ih (fun request member => sizes request (List.mem_cons_of_mem _ member)) row later

theorem packet_domain {S B : Type} (registry : List NativeLookupBindGeometry.Parameters) (requests : Vector Request)
    (geometry : NativeSharedLookupPreflight.Output) (proof : NativeSharedLookupProofData.Proof S B)
    (accepted : NativeSharedLookupProofShape.Accepted registry (requests.val.map Request.toModel) geometry proof.helperOpenings.val.length proof.values)
    (small : Small requests) : NativeChildParentFraming.PacketDomain proof.multiplicities := by
  have paired := accepted.multiplicities
  have lengths := multiplicity_lengths _ _ paired (by
    intro request member
    obtain ⟨original,originalMember,same⟩ := List.mem_map.mp member
    subst request
    simpa only [Request.toModel,NativeLookupRequestWire.Table.values,List.length_map] using (small.2 original originalMember).1)
  have count : proof.multiplicities.groups.val.length ≤ 2^21 := by
    have same := paired.length_eq
    change (proof.multiplicities.groups.val.map Subtype.val).length = (requests.val.map Request.toModel).length at same
    simp only [List.length_map] at same
    exact same.le.trans small.1
  have widths : ∀ row ∈ proof.multiplicities.groups.val, row.val.length ≤ 2^21 := by
    intro row member
    exact lengths row.val (List.mem_map_of_mem member)
  have grouped := table_length proof.multiplicities.groups (2^21) widths
  have total := Nat.mul_le_mul_left (9+9*2^21) count
  have flat := SharedProofSerializationDomain.flattened_le_grouped proof.multiplicities
  have bound : (NativeLookupMultiplicityWire.grouped proof.multiplicities).length ≤ 9+(9+9*2^21)*2^21 := by
    change (NativeLookupRequestWire.tableCodec.encode proof.multiplicities.groups).length ≤ _
    omega
  constructor
  · exact lt_of_le_of_lt bound (by decide +kernel : 9+(9+9*2^21)*2^21 < TranscriptFrame.lengthLimit)
  · exact lt_of_le_of_lt (show (NativeLookupMultiplicityWire.flattened proof.multiplicities).length ≤ 18+(9+9*2^21)*2^21 by omega)
      (by decide +kernel : 18+(9+9*2^21)*2^21 < TranscriptFrame.lengthLimit)

end FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds
