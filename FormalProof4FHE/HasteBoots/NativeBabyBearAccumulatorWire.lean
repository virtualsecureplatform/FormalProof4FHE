module

public import FormalProof4FHE.HasteBoots.NativeBabyBearWordCodec
public import FormalProof4FHE.HasteBoots.NativeCanonicalLookupWire
public import FormalProof4FHE.HasteBoots.NativeExactCodec

@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeBabyBearAccumulatorWire

open NativePrefixCodec (Codec Vector product usize)
open NativeBabyBearWordCodec (Row rowCodec)
open NativeUsizeMessage (Usize)
open NativeCanonicalLookupWire (Source sourcesCodec)
open NativeTranscript (Transcript)
open InputIndexedOracle (Input)

/-- The unmasked canonical accumulator frame binds its shape, both normalized
coefficient endpoints, and the ordered commitment context/root pairs. -/
abbrev Fields := (Usize × Usize × Usize) × Row × Row × Vector Source

def codec : Codec Fields :=
  product (product usize (product usize usize)) (product rowCodec (product rowCodec sourcesCodec))

def label : Input := NativeTranscript.utf8 "packed accumulator canonical linkage v1"

def frame (fields : Fields) : TranscriptFrame.Frame :=
  ⟨1, label, codec.encode fields⟩

def fromEnd (distance : ℕ) (input : Input) : Option Fields := do
  let frames ← TranscriptFrame.decodeAll input
  let entry ← frames.reverse[distance]?
  if entry.kind = 1 ∧ entry.label = label then NativeExactCodec.read codec entry.message else none

theorem fromEnd_complete (input : Input) (before after : List TranscriptFrame.Frame)
    (fields : Fields)
    (decoded : TranscriptFrame.decodeAll input = some (before ++ frame fields :: after)) :
    fromEnd after.length input = some fields := by
  simp only [fromEnd, decoded, Option.bind_eq_bind, Option.bind_some]
  rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.getElem?_append_right (by simp),
    List.length_reverse, Nat.sub_self]
  simp only [List.singleton_append, List.getElem?_cons_zero, Option.bind_some, frame, and_self, ite_true,
    NativeExactCodec.read_encode]

@[irreducible] def fits (fields : Fields) : Bool :=
  decide ((codec.encode fields).length < TranscriptFrame.lengthLimit)

theorem fits_iff (fields : Fields) :
    fits fields = true ↔ (codec.encode fields).length < TranscriptFrame.lengthLimit := by
  unfold fits
  exact Iff.of_eq (@decide_eq_true_eq ((codec.encode fields).length < TranscriptFrame.lengthLimit) _)

def append (parent : Transcript) (fields : Fields) : Transcript :=
  NativeTranscript.appendBytes parent label (codec.encode fields)

@[irreducible] def appendChecked (parent : Transcript) (fields : Fields) : Option Transcript :=
  if fits fields then some (append parent fields) else none

theorem appendChecked_origin (parent bound : Transcript) (fields : Fields)
    (completed : appendChecked parent fields = some bound) :
    bound = append parent fields ∧ (codec.encode fields).length < TranscriptFrame.lengthLimit := by
  unfold appendChecked at completed
  split at completed
  · exact ⟨(Option.some.inj completed).symm, (fits_iff fields).mp ‹_›⟩
  · contradiction

theorem decode_encode (fields : Fields) : NativeExactCodec.read codec (codec.encode fields) = some fields :=
  NativeExactCodec.read_encode codec fields

end FormalProof4FHE.HasteBoots.NativeBabyBearAccumulatorWire
