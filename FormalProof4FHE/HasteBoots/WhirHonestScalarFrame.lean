module
public import FormalProof4FHE.HasteBoots.WhirSharedSumcheck
import all Init.Data.String.Defs

@[expose] public section
/-! Distinguish the WHIR scalar labels even from the deferred batch gamma.
Index 7 from the end is the low byte of the field count. Indices 32 and
47 select the last and sixteenth-last bytes of the label after the 8-byte
length and 24-byte payload. These pairs cover both WHIR scalar tags
and the six auxiliary gate and batching tags. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestScalarFrame
open InputIndexedOracle NativeTranscript
open TranscriptFrame (encode littleEndian)
open WhirSharedSumcheck (alphaTag gammaTag)
open NativeRootMessage (Digest)
noncomputable section

def other (x : Input) := (x.reverse[47]?,x.reverse[32]?) ∉
  ([(some 117,some 49),(some 82,some 49),(some 116,some 49),(some 111,some 49),
    (some 99,some 49),(some 103,some 114),(some 107,some 122)] : List (Option Byte × Option Byte))

def clear (x : Input) := x.head? ≠ some 0 ∨ x.reverse[7]? ≠ some 4 ∨ other x

def frame (tag : Input) :=
  encode ⟨4,tag,littleEndian 16 NativeFields.goldilocksModulus ++ littleEndian 8 4⟩

def allowed (tag : Input) := 47 < (frame tag).length ∧ other (frame tag)

private theorem back (pre last : Input) (i : ℕ) (h : i < last.length) :
    (pre ++ last).reverse[i]? = last.reverse[i]? := by
  rw [List.reverse_append,List.getElem?_append_left (by simpa using h)]

theorem field (tr : Transcript) (tag : Input) (h : allowed tag) :
    clear (beginField tr tag NativeFields.goldilocksModulus 4).run.1.pending.input := by
  right
  right
  change other (tr.input ++ frame tag)
  unfold other
  rw [back _ _ _ h.1,back _ _ 32 ((by decide : 32 ≤ 47).trans_lt h.1)]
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

def later (tag : Input) := 47 < (frame tag).length ∧ (frame tag).reverse[7]? = some 4 ∧
  ¬ other (frame tag)

theorem blockedFor (pr : Digest) (tag pre : Input) (h : pre.head? = some 0)
    (label : later tag) : ¬ clear (WhirRowSearch.streamKey pr tag pre) := by
  let tr := NativeExtensionRequest.prepare (TypedFieldRequest.prepare ⟨pre,pr⟩ .scalar) 4 7
  change ¬ clear (tr.input ++ frame tag)
  obtain ⟨size,count,matchTag⟩ := label
  rintro (bad | bad | bad)
  · exact bad (front _ _ (front _ _ (front _ _ (front _ _ h))))
  · apply bad
    rw [back _ _ _ (by omega)]
    exact count
  · unfold other at bad
    rw [back _ _ _ size,back _ _ 32 (by omega)] at bad
    exact matchTag bad

theorem blocked (pr : Digest) (tag pre : Input) (h : pre.head? = some 0)
    (label : tag = alphaTag ∨ tag = gammaTag) :
    ¬ clear (WhirRowSearch.streamKey pr tag pre) := by
  apply blockedFor pr tag pre h
  rcases label with rfl|rfl <;> unfold later other <;> decide +kernel

end
end FormalProof4FHE.HasteBoots.WhirHonestScalarFrame
