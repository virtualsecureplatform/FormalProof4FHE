module
public import FormalProof4FHE.HasteBoots.NativeGoldLinearWire
public import FormalProof4FHE.HasteBoots.CheckedPcsMetadataSize
@[expose] public section

/-! Raw ordered source-pair and linear-relation encodings. Bounds retain
every original context/root pair, coefficient and source index. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldLinearFrameSize
open NativePrefixCodec (Vector product vector)
open NativeGoldLinearWire (Relation Relations)

theorem keys_length (keys : Vector NativeCanonicalLookupWire.Source) :
    ((vector (product NativeByteCodec.digest NativeByteCodec.digest)).encode keys).length ≤ 9+128*keys.val.length := by
  have body := CheckedPcsMetadataSize.flatMap_length_le
    (product NativeByteCodec.digest NativeByteCodec.digest).encode keys.val 128 (by
      intro value _
      change (List.ofFn value.1 ++ List.ofFn value.2).length ≤ 128
      simp)
  have header := NativeUsizeMessage.encode_length (⟨keys.val.length,keys.property⟩ : NativeUsizeMessage.Usize)
  change (NativeUsizeMessage.encode ⟨keys.val.length,keys.property⟩ ++
    keys.val.flatMap (product NativeByteCodec.digest NativeByteCodec.digest).encode).length ≤ _
  rw [List.length_append]
  omega

theorem relation_length (relation : Relation) :
    (NativeGoldLinearWire.relationCodec.encode relation).length ≤ 9+18*relation.val.length := by
  have body := CheckedPcsMetadataSize.flatMap_length_le
    (product NativePrefixCodec.usize NativePrefixCodec.usize).encode relation.val 18 (by
      intro value _
      have coefficient := NativeUsizeMessage.encode_length value.1
      have index := NativeUsizeMessage.encode_length value.2
      change (NativeUsizeMessage.encode value.1 ++ NativeUsizeMessage.encode value.2).length ≤ 18
      rw [List.length_append]
      omega)
  have header := NativeUsizeMessage.encode_length (⟨relation.val.length,relation.property⟩ : NativeUsizeMessage.Usize)
  change (NativeUsizeMessage.encode ⟨relation.val.length,relation.property⟩ ++
    relation.val.flatMap (product NativePrefixCodec.usize NativePrefixCodec.usize).encode).length ≤ _
  rw [List.length_append]
  omega

theorem relations_length (relations : Relations) (terms : ℕ)
    (sizes : ∀ relation ∈ relations.val, relation.val.length ≤ terms) :
    (NativeGoldLinearWire.relationsCodec.encode relations).length ≤ 9+(9+18*terms)*relations.val.length := by
  have body := CheckedPcsMetadataSize.flatMap_length_le NativeGoldLinearWire.relationCodec.encode relations.val (9+18*terms) (by
    intro relation member
    exact (relation_length relation).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 18 (sizes relation member)) 9))
  have header := NativeUsizeMessage.encode_length (⟨relations.val.length,relations.property⟩ : NativeUsizeMessage.Usize)
  change (NativeUsizeMessage.encode ⟨relations.val.length,relations.property⟩ ++
    relations.val.flatMap NativeGoldLinearWire.relationCodec.encode).length ≤ _
  rw [List.length_append]
  omega

theorem payload_length (keys : Vector NativeCanonicalLookupWire.Source) (relations : Relations) (terms : ℕ)
    (sizes : ∀ relation ∈ relations.val, relation.val.length ≤ terms) :
    (NativeGoldLinearWire.payload keys relations).length ≤ 18+128*keys.val.length+(9+18*terms)*relations.val.length := by
  have keysSize := keys_length keys
  have relationsSize := relations_length relations terms sizes
  change (((vector (product NativeByteCodec.digest NativeByteCodec.digest)).encode keys) ++
    NativeGoldLinearWire.relationsCodec.encode relations).length ≤ _
  rw [List.length_append]
  omega

end FormalProof4FHE.HasteBoots.NativeGoldLinearFrameSize
