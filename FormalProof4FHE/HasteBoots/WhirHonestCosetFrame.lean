module
public import FormalProof4FHE.HasteBoots.WhirGroundQueries
import all Init.Data.String.Defs

@[expose] public section
/-! Coset requests end in the final label byte followed by a length
and an eight-byte count. The label ends in ASCII '1'. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCosetFrame
open InputIndexedOracle NativeTranscript
open TranscriptFrame (littleEndian encode sized)
open WhirJointQueries (queryInput afterNonce seedPhase Nonce)
noncomputable section

def clear (x : Input) := x.head? ≠ some 0 ∨ x.reverse[16]? ≠ some 49

private theorem back (pre last : Input) (h : 16 < last.length) :
    (pre ++ last).reverse[16]? = last.reverse[16]? := by
  rw [List.reverse_append,List.getElem?_append_left (by simpa using h)]

private theorem atEnd (pre msg : Input) (h : msg.length = 8) :
    (pre ++ encode ⟨2,utf8 "WHIR coset queries v1",msg⟩).reverse[16]? = some 49 := by
  rw [back _ _ (by rw [TranscriptFrame.encode_length]; dsimp only; omega)]
  let hdr := (2 : Byte) :: (sized (utf8 "WHIR coset queries v1") ++ littleEndian 8 8)
  have eq : encode ⟨2,utf8 "WHIR coset queries v1",msg⟩ = hdr ++ msg := by
    simp only [hdr,encode,sized,h,List.cons_append,List.append_assoc]
    rfl
  rw [eq,List.reverse_append,List.getElem?_append_right (by rw [List.length_reverse,h]; decide),
    List.length_reverse,h]
  decide +kernel

private theorem front (x y : Input) (h : x.head? = some 0) :
    (x ++ y).head? = some 0 := by
  cases x with
  | nil => cases h
  | cons => exact h

theorem blocked (tr : Transcript) (h : tr.input.head? = some 0) (w : World) (n : Nonce) (t : ℕ) :
    ¬ clear (queryInput (seedPhase tr w).run.1 n t) := by
  rintro (bad | bad)
  · apply bad
    unfold queryInput afterNonce requestInput appendBytes seedPhase absorb
    rw [challenge_state]
    exact front _ _ (front _ _ (front _ _ (front _ _ h)))
  · exact bad (atEnd _ (littleEndian 8 (t*8)) (TranscriptFrame.littleEndian_length _ _))

theorem field (tr : Transcript) (tag : Input) (n : ℕ) :
    clear (beginField tr tag NativeFields.goldilocksModulus n).run.1.pending.input := by
  right
  let msg := littleEndian 16 NativeFields.goldilocksModulus ++ littleEndian 8 n
  have eq : (beginField tr tag NativeFields.goldilocksModulus n).run.1.pending.input =
      (tr.input ++ ((4 : Byte) :: (sized tag ++ littleEndian 8 msg.length))) ++ msg := by
    change tr.input ++ encode ⟨4,tag,msg⟩ = _
    simp only [encode,sized,List.cons_append,List.append_assoc]
    rfl
  rw [eq,back _ msg (by simp [msg,TranscriptFrame.littleEndian_length])]
  unfold msg
  rw [List.reverse_append,List.getElem?_append_right (by simp [TranscriptFrame.littleEndian_length]),
    List.length_reverse,TranscriptFrame.littleEndian_length]
  decide +kernel

theorem child (tr : Transcript) :
    clear (requestInput tr (utf8 "classical child seed") 64) := by
  right
  unfold requestInput absorb
  rw [back _ _ (by decide +kernel)]
  decide +kernel

theorem checkpoint (tr : Transcript) :
    clear (absorb tr 8 (utf8 "parent checkpoint") []).input := by
  right
  unfold absorb
  rw [back _ _ (by decide +kernel)]
  decide +kernel

end
end FormalProof4FHE.HasteBoots.WhirHonestCosetFrame
