module

public import FormalProof4FHE.HasteBoots.NativeByteCodec
public import FormalProof4FHE.HasteBoots.NativeFieldWire

@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeBabyBearWordCodec

open NativeFieldRepresentation (BabyWord)
open NativePrefixCodec (Codec usize vector)
open InputIndexedOracle (Input)

/-- A native word stores the raw Montgomery representative. The range check
mirrors the BabyBear newtype check before any field arithmetic. -/
def wordCodec : Codec BabyWord where
  encode := NativeFieldWire.baby
  read := fun bytes => (usize.read bytes).bind fun (word, suffix) =>
    if fits : word.val < NativeFields.babyBearModulus then some (⟨word.val, fits⟩, suffix) else none
  read_encode := by
    intro word suffix
    change (usize.read (usize.encode (NativeFieldWire.babyU64 word) ++ suffix)).bind _ = _
    rw [usize.read_encode, Option.bind_some]
    exact dite_eq_left word.isLt

theorem word_rejects_out_of_range (word : NativeUsizeMessage.Usize) (suffix : Input)
    (outside : NativeFields.babyBearModulus ≤ word.val) :
    wordCodec.read (usize.encode word ++ suffix) = none := by
  change ((usize.read (usize.encode word ++ suffix)).bind _) = none
  rw [usize.read_encode, Option.bind_some]
  exact dite_eq_right (Nat.not_lt.mpr outside)

abbrev Row := NativePrefixCodec.Vector BabyWord

def rowCodec : Codec Row := vector wordCodec

end FormalProof4FHE.HasteBoots.NativeBabyBearWordCodec
