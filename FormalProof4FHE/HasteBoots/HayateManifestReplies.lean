module
public import FormalProof4FHE.HasteBoots.HayateGeometryBindings

@[expose] public section
/-!
# Reconstructing the prescribed stacked replies from a lookup header

Only the two stack contexts and the slot identifiers are used.
The little-endian counters are exact at all supported widths.
The log check is separate from the page decoder.
-/
namespace FormalProof4FHE.HasteBoots.HayateManifestReplies

open HayateLookupRead (Manifest)
open HayateHashInputs (stackInput slotInput)
open HayateGeometryBindings (stacked)
open NativeTranscript (utf8)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input)
open TranscriptFrame (lengthLimit littleEndian fromLittleEndian)
open scoped Classical
noncomputable section
set_option maxRecDepth 12000

variable {s vars : ℕ} (matrix : Digest) (m : Manifest s)

theorem distinct (hi : 3 ≤ vars) (lo : vars < lengthLimit) :
    stackInput matrix (vars-3) 8 ≠ stackInput matrix vars 8 := by
  intro eq
  have e := congrArg fromLittleEndian (List.append_cancel_left (List.append_cancel_right eq))
  rw [TranscriptFrame.fromLittleEndian_littleEndian _ _ (show vars-3 < lengthLimit by omega),
    TranscriptFrame.fromLittleEndian_littleEndian _ _ lo] at e
  omega

theorem separate (ctx : Digest) (vars i : ℕ) :
    slotInput ctx i ≠ stackInput matrix vars 8 := by
  intro eq
  have h := congrArg List.length eq
  simp only [slotInput,stackInput,List.length_append,List.length_ofFn,
    TranscriptFrame.littleEndian_length] at h
  exact (by decide : (utf8 "HasteBoots StackedVirtualPcs slot v16").length + 64 + 8 ≠
    (utf8 "HasteBoots StackedVirtualPcs ctx v16").length + 64 + 8 + 8) h

def index (ctx : Digest) (x : Input) :=
  fromLittleEndian (x.drop (utf8 "HasteBoots StackedVirtualPcs slot v16" ++ List.ofFn ctx).length)

theorem index_ok (ctx : Digest) (i : ℕ) (h : i < lengthLimit) : index ctx (slotInput ctx i) = i := by
  rw [index,slotInput,List.drop_left,TranscriptFrame.fromLittleEndian_littleEndian _ _ h]

def reply (matrix : Digest) (m : Manifest s) (vars : ℕ) (x : Input) : Digest :=
  if x = stackInput matrix vars 8 then m.helper
  else if x = stackInput matrix (vars-3) 8 then m.source
  else if h : index m.source x < s then m.roots ⟨_,h⟩
  else 0

theorem helper (vars : ℕ) : reply matrix m vars (stackInput matrix vars 8) = m.helper :=
  ite_eq_left rfl

theorem source (hi : 3 ≤ vars) (lo : vars < lengthLimit) :
    reply matrix m vars (stackInput matrix (vars-3) 8) = m.source := by
  rw [reply,ite_eq_right (distinct matrix hi lo),ite_eq_left rfl]

theorem root (vars : ℕ) (cap : s ≤ lengthLimit) (i : Fin s) :
    reply matrix m vars (slotInput m.source i.val) = m.roots i := by
  simp only [reply,separate,ite_false,index_ok m.source i.val (i.isLt.trans_le cap),i.isLt,
    dite_true,Fin.eta]

theorem reconstructed (hi : 3 ≤ vars) (lo : vars < lengthLimit) (cap : s ≤ lengthLimit) :
    stacked s vars matrix (reply matrix m vars) = m := by
  simp only [stacked,source matrix m hi lo,helper,root matrix m vars cap]

end
end FormalProof4FHE.HasteBoots.HayateManifestReplies
