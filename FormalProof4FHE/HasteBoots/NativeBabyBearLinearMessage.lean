module

public import FormalProof4FHE.HasteBoots.NativeGoldLinearMessage
public import FormalProof4FHE.HasteBoots.NativeExactCodec

@[expose] public section

/-! BabyBear coefficients are canonical Montgomery u32 words. Standard
bincode uses the same unsigned varint spelling as usize on this range. -/
namespace FormalProof4FHE.HasteBoots.NativeBabyBearLinearMessage

open NativeFields (babyBearModulus)
open NativeFieldRepresentation (BabyWord)
open NativePrefixCodec (Codec Vector product vector usize)
open NativeUsizeMessage (Usize)

abbrev Data := Vector NativeCanonicalLookupWire.Source × Vector (Vector (BabyWord × Usize))

def label := NativeGoldLinearMessage.label

def widen (word : BabyWord) : Usize :=
  ⟨word.val, word.isLt.trans (by decide : babyBearModulus < 2 ^ 64)⟩

def wordCodec : Codec BabyWord where
  encode word := usize.encode (widen word)
  read bytes := (usize.read bytes).bind fun (word, suffix) =>
    if fits : word.val < babyBearModulus then some (⟨word.val, fits⟩, suffix) else none
  read_encode := by
    intro word suffix
    rw [usize.read_encode, Option.bind_some]
    exact dite_eq_left word.isLt

def codec : Codec Data :=
  product NativeCanonicalLookupWire.sourcesCodec (vector (vector (product wordCodec usize)))

private def mapVector {A B : Type} (f : A → B) (xs : Vector A) : Vector B :=
  ⟨xs.val.map f, by simpa only [List.length_map] using xs.property⟩

private theorem vector_encode_map {A B : Type} (left : Codec A) (right : Codec B)
    (f : A → B) (same : ∀ value, left.encode value = right.encode (f value)) (items : Vector A) :
    (vector left).encode items = (vector right).encode (mapVector f items) := by
  simp only [vector, mapVector, List.length_map, List.flatMap_map, ← same]

/-- A BabyBear frame can be read by the shared root ledger's unsigned-word
parser because the coefficient payload has the same variable-length grammar. -/
private theorem encode_widen (data : Data) :
    codec.encode data = NativeGoldLinearMessage.codec.encode
      (data.1, mapVector (mapVector (fun term => (widen term.1, term.2))) data.2) := by
  change NativeCanonicalLookupWire.sourcesCodec.encode data.1 ++
    (vector (vector (product wordCodec usize))).encode data.2 =
    NativeCanonicalLookupWire.sourcesCodec.encode data.1 ++
    (vector (vector (product usize usize))).encode (mapVector (mapVector (fun term => (widen term.1, term.2))) data.2)
  congr 1
  apply vector_encode_map
  intro relation
  apply vector_encode_map
  intro term
  rfl

theorem ledger_reads (data : Data) :
    (NativeExactCodec.read NativeGoldLinearMessage.codec (codec.encode data)).map (fun bound => bound.1.val) =
      some data.1.val := by
  rw [encode_widen, NativeExactCodec.read_encode]
  rfl

end FormalProof4FHE.HasteBoots.NativeBabyBearLinearMessage
