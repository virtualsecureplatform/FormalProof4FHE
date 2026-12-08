module
public import FormalProof4FHE.HasteBoots.ConstructedGoldRoleSourceDescriptors
public import FormalProof4FHE.HasteBoots.NativeGoldProfileFrames
public import FormalProof4FHE.HasteBoots.HonestMerkleTranscript
public import FormalProof4FHE.HasteBoots.NativeGoldColumnAuthentication
import all Init.Data.String.Defs
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsSetupInputLengths
open BinaryTree
open ClassicalGoldRoleBundle (Bundle Stage parameters)
open NativeRootMessage (Digest)
open NativeLookupRequestWire (Row)
open InputIndexedOracle (Input)
noncomputable section

private theorem word_bytes (xs : List NativeFieldRepresentation.GoldWord) :
    (xs.flatMap NativePrefixCodec.usize.encode).length ≤ 9*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    have first := NativeUsizeMessage.encode_length x
    change (NativeUsizeMessage.encode x).length + _ ≤ _
    omega

theorem leaf_bytes (row : Row) : (NativeGoldColumnAuthentication.leafInput row).length ≤ 32 + 9*row.val.length := by
  have domain : NativeFieldWire.columnDomain.length = 23 := by decide +kernel
  change (NativeFieldWire.columnDomain ++ (NativeUsizeMessage.encode ⟨row.val.length,row.property⟩ ++
      row.val.flatMap NativePrefixCodec.usize.encode)).length ≤ _
  rw [List.length_append,List.length_append,domain]
  have prefixBytes := NativeUsizeMessage.encode_length ⟨row.val.length,row.property⟩
  have words := word_bytes row.val
  omega

/-- Covers each query as it appears, including repeated leaves and internal nodes. -/
theorem tree_input_bound {s : Skeleton} (payloads : LeafData Row s) (labels : FullData Digest s)
    (small : ∀ i, (payloads.get i).val.length ≤ 8192) :
    ∀ q ∈ HonestMerkleTranscript.queries NativeGoldColumnAuthentication.encoding payloads labels, q.1.length ≤ 73760 := by
  induction payloads with
  | leaf payload =>
    cases labels
    intro q h
    obtain rfl := List.mem_singleton.mp h
    have words : payload.val.length ≤ 8192 := small .ofLeaf
    exact (leaf_bytes payload).trans (by omega)
  | internal left right ihLeft ihRight =>
    cases labels with
    | internal root lt rt =>
      intro q h
      simp only [HonestMerkleTranscript.queries,List.mem_append,List.mem_singleton] at h
      rcases h with (h | h) | rfl
      · exact ihLeft lt (fun i => small (.ofLeft i)) q h
      · exact ihRight rt (fun i => small (.ofRight i)) q h
      · change (List.ofFn lt.getRootValue ++ List.ofFn rt.getRootValue).length ≤ 73760
        rw [List.length_append,List.length_ofFn,List.length_ofFn]
        decide

theorem column_words (bundle : Bundle) (s : Stage) (used : s = .coefficients ∨ s = .finalCoefficients) :
    2^(parameters bundle s).leftVariables.val*(parameters bundle s).width.val*(parameters bundle s).code.blockWidth.val ≤ 8192 := by
  obtain ⟨_,width,left,_⟩ := ClassicalGoldRoleBundle.stage_geometry bundle s
  rw [left,width,ConstructedGoldRoleSourceDescriptors.block_width]
  rcases used with rfl | rfl <;> decide

private theorem bytes_length (data : NativePrefixCodec.Vector InputIndexedOracle.Byte) :
    (NativeByteCodec.bytes.encode data).length ≤ 9+data.val.length := by
  rw [NativeByteCodec.bytes_encode,List.length_append]
  exact Nat.add_le_add_right (NativeUsizeMessage.encode_length _) _

theorem context_bytes (bundle : Bundle) (stage : Stage) :
    (NativeGoldPbsParameters.contextInput (parameters bundle stage)).length ≤ 512 := by
  let p := parameters bundle stage
  let entry := ClassicalGoldRoleBundle.entry bundle (ClassicalGoldRoleBundle.roleIndex stage)
  have good := ClassicalGoldRoleBundle.entry_good bundle (ClassicalGoldRoleBundle.roleIndex stage)
  have spec := NativeGoldBlockCode.build_spec (ConstructedGoldTargets.tables entry good)
    entry.request.message entry.request.block entry.request.blowup entry.initialized.parameters.code (ConstructedGoldTargets.entry_build entry good)
  have modulus : p.code.modulus = NativeBrakedownContext.modulus := spec.modulus
  have prime : (NativeByteCodec.bytes.encode NativeBrakedownContext.modulus).length ≤ 29 := by
    apply (bytes_length _).trans
    decide +kernel
  have tag : (NativeByteCodec.bytes.encode NativeGoldBlockCode.domain).length ≤ 40 := by
    apply (bytes_length _).trans
    decide +kernel
  have codeSize : (NativeGoldBlockCode.codec.encode p.code).length ≤ 74 := by
    rw [NativeGoldBlockCode.serialize_fields,modulus]
    simp only [List.length_append]
    change _ + (_ + (_ + (_ + (_ + (NativeUsizeMessage.encode p.code.domainRoot).length)))) ≤ _
    have a := NativeUsizeMessage.encode_length p.code.messageLength
    have b := NativeUsizeMessage.encode_length p.code.blockWidth
    have c := NativeUsizeMessage.encode_length p.code.messageBlocks
    have d := NativeUsizeMessage.encode_length p.code.blocks
    have e := NativeUsizeMessage.encode_length p.code.domainRoot
    omega
  change (NativeBrakedownContext.domain ++ (NativeByteCodec.bytes.encode NativeBrakedownContext.modulus ++
    NativeUsizeMessage.encode p.numVariables ++ NativeUsizeMessage.encode p.width ++ NativeUsizeMessage.encode p.leftVariables ++
    NativeUsizeMessage.encode p.queries ++ NativeUsizeMessage.encode p.code.blockWidth ++ NativeUsizeMessage.encode p.code.blocks ++
    NativeByteCodec.bytes.encode NativeGoldBlockCode.domain ++ NativeGoldBlockCode.codec.encode p.code)).length ≤ 512
  simp only [List.length_append]
  have dom : NativeBrakedownContext.domain.length ≤ 64 := by decide +kernel
  have a := NativeUsizeMessage.encode_length p.numVariables
  have b := NativeUsizeMessage.encode_length p.width
  have c := NativeUsizeMessage.encode_length p.leftVariables
  have d := NativeUsizeMessage.encode_length p.queries
  have e := NativeUsizeMessage.encode_length p.code.blockWidth
  have f := NativeUsizeMessage.encode_length p.code.blocks
  omega

theorem profile_bytes (bundle : Bundle) :
    (NativeGoldProfileParent.idInput (NativeGoldProfileConstruction.description bundle.specification)).length ≤ 2080 := by
  unfold NativeGoldProfileParent.idInput
  rw [List.length_append]
  have prefixBytes : (NativeTranscript.utf8 "HasteBoots classical profile v1").length ≤ 32 := by decide +kernel
  exact Nat.add_le_add prefixBytes (NativeGoldProfileFrames.description_length _)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsSetupInputLengths
