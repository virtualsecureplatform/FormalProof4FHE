module
public import FormalProof4FHE.HasteBoots.WhirSharedSumcheck
import all Init.Data.String.Defs

@[expose] public section
/-! Distinguish the WHIR scalar labels even from the deferred batch gamma.
Index 7 from the end is the low byte of the field count. Index 43
is 11 bytes back into the label after the 8-byte length and 24-byte payload. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestScalarFrame
open InputIndexedOracle NativeTranscript
open TranscriptFrame (encode littleEndian)
open WhirSharedSumcheck (alphaTag gammaTag)
open NativeRootMessage (Digest)
noncomputable section

def other (x : Input) := x.reverse[43]? ≠ some 101 ∧ x.reverse[43]? ≠ some 105

def clear (x : Input) := x.head? ≠ some 0 ∨ x.reverse[7]? ≠ some 4 ∨ other x

def frame (tag : Input) :=
  encode ⟨4,tag,littleEndian 16 NativeFields.goldilocksModulus ++ littleEndian 8 4⟩

def allowed (tag : Input) := 43 < (frame tag).length ∧ other (frame tag)

private theorem back (pre last : Input) (i : ℕ) (h : i < last.length) :
    (pre ++ last).reverse[i]? = last.reverse[i]? := by
  rw [List.reverse_append,List.getElem?_append_left (by simpa using h)]

theorem field (tr : Transcript) (tag : Input) (h : allowed tag) :
    clear (beginField tr tag NativeFields.goldilocksModulus 4).run.1.pending.input := by
  right
  right
  change other (tr.input ++ frame tag)
  unfold other
  rw [back _ _ _ h.1]
  exact h.2

theorem child (tr : Transcript) :
    clear (requestInput tr (utf8 "classical child seed") 64) := by
  right
  left
  unfold requestInput absorb
  rw [back _ _ _ (by decide +kernel)]
  decide +kernel

theorem checkpoint (tr : Transcript) :
    clear (absorb tr 8 (utf8 "parent checkpoint") []).input := by
  right
  left
  unfold absorb
  rw [back _ _ _ (by decide +kernel)]
  decide +kernel

private theorem front (x y : Input) (h : x.head? = some 0) :
    (x ++ y).head? = some 0 := by
  cases x with
  | nil => cases h
  | cons => exact h

theorem blocked (pr : Digest) (tag pre : Input) (h : pre.head? = some 0)
    (label : tag = alphaTag ∨ tag = gammaTag) :
    ¬ clear (WhirRowSearch.streamKey pr tag pre) := by
  let tr := NativeExtensionRequest.prepare (TypedFieldRequest.prepare ⟨pre,pr⟩ .scalar) 4 7
  change ¬ clear (tr.input ++ frame tag)
  have size : 43 < (frame tag).length := by rcases label with rfl|rfl <;> decide +kernel
  rintro (bad | bad | bad)
  · exact bad (front _ _ (front _ _ (front _ _ (front _ _ h))))
  · apply bad
    rw [back _ _ _ (by omega)]
    rcases label with rfl|rfl <;> decide +kernel
  · unfold other at bad
    rw [back _ _ _ size] at bad
    rcases label with rfl|rfl
    · exact bad.1 (by decide +kernel)
    · exact bad.2 (by decide +kernel)

end
end FormalProof4FHE.HasteBoots.WhirHonestScalarFrame
