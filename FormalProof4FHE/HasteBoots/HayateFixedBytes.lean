module
public import FormalProof4FHE.HasteBoots.WhirProofBytes

@[expose] public section
/-!
# Shared fixed-width byte readers

The same tuple reader is used for fixed bincode arrays and matrix
leaves. The two length prefixes on sextic coordinates are different.
WHIR hashes a fixed eight-byte integer. Bincode sends a varint.
-/
namespace FormalProof4FHE.HasteBoots.HayateFixedBytes

open InputIndexedOracle (Input)
open NativePrefixCodec (Codec readCount)
open NativeExactCodec (read)
open WhirMultiProof (Raw array)
open WhirProofBytes (word)
open TranscriptFrame (littleEndian)

variable {A : Type}

def tuple (c : Codec A) (n : ℕ) : Codec (Fin n → A) where
  encode := array c.encode
  read data := (readCount c n data).bind fun p =>
    if len : p.1.length = n then some (fun i => p.1[i.val]'(by rw [len];exact i.isLt),p.2)
    else none
  read_encode f xs := by
    have h := NativePrefixCodec.readCount_encode c (List.ofFn f) xs
    rw [List.length_ofFn] at h
    simp only [array,h,Option.bind_some,List.length_ofFn,dite_true,List.getElem_ofFn]

def prefixed (pre : Input) (c : Codec A) : Codec A where
  encode x := pre ++ c.encode x
  read input :=
    if input.take pre.length = pre then c.read (input.drop pre.length) else none
  read_encode x rest := by
    rw [List.append_assoc,List.take_left,ite_eq_left rfl,List.drop_left,c.read_encode]

def sextic := prefixed (littleEndian 8 6) (tuple word 6)

def strip (n : ℕ) (codec : Codec A) (x : Input) := read codec (x.drop n)

theorem complete (n : ℕ) (pre : Input) (len : pre.length = n)
    (codec : Codec A) (v : A) : strip n codec (pre ++ codec.encode v) = some v := by
  subst n
  rw [strip,List.drop_left,NativeExactCodec.read_encode]

theorem exact (n : ℕ) (codec : Codec A) (x : Input) (v : A) :
    strip n codec x = some v ↔ codec.encode v = x.drop n :=
  NativeExactCodec.read_iff _ _ _

end FormalProof4FHE.HasteBoots.HayateFixedBytes
