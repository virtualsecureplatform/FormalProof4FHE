module
public import FormalProof4FHE.HasteBoots.HayateFixtureData

@[expose] public section
/-!
# Prefix codecs for the public run export

The transport starts with a fixed tag, a layout byte and a gate
count in the supported range. Its labels, messages, setup and
header carry byte lengths. Read those byte blocks in one slice,
keeping the same canonical vector encoding.
-/
namespace FormalProof4FHE.HasteBoots.HayateFixtureWire

open InputIndexedOracle (Byte Input)
open NativeRootMessage (Digest)
open NativeTranscript (utf8)
open NativePrefixCodec (Codec product usize vector fixed)
open NativeUsizeMessage (Usize)
open NativeByteCodec (byte digest)
open HayateLocations (Version)
open HayateStatementWords (Cipher cipher value)
open HayateFixtureData (Data)
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500

abbrev Vec := NativePrefixCodec.Vector
abbrev Blob := Vec Byte

def blob : Codec Blob where
  encode z := usize.encode ⟨z.val.length,z.property⟩ ++ z.val
  read xs := (usize.read xs).bind fun (n,rest) =>
    let z := rest.take n.val
    if h : z.length = n.val then
      some (⟨z,by rw [h]; exact n.isLt⟩,rest.drop n.val)
    else none
  read_encode := by
    intro z rest
    rw [List.append_assoc,usize.read_encode,Option.bind_some]
    simp only [List.take_left,List.drop_left,dite_true]

theorem bytes (z : Blob) : blob.encode z = NativeByteCodec.bytes.encode z :=
  (NativeByteCodec.bytes_encode z).symm

structure Shape where
  layout : Version
  count : ℕ
  positive : 1 ≤ count
  small : count ≤ 1024

def magic := utf8 "HayatePQ2"

def flag : Version → Byte
  | .fused => 0
  | .prefixed => 1

def fields (h : Shape) : Byte × Usize :=
  (flag h.layout,⟨h.count,Nat.lt_of_le_of_lt h.small (by decide)⟩)

def parse (x : Byte × Usize) : Option Shape :=
  if h : 1 ≤ x.2.val ∧ x.2.val ≤ 1024 then
    if x.1 = 0 then some ⟨.fused,x.2.val,h.1,h.2⟩
    else if x.1 = 1 then some ⟨.prefixed,x.2.val,h.1,h.2⟩ else none
  else none

theorem shape (h : Shape) : parse (fields h) = some h := by
  rcases h with ⟨v,k,lo,hi⟩
  cases v <;> simp [parse,fields,flag,lo,hi]

def tag : Codec Shape where
  encode h := magic ++ (product byte usize).encode (fields h)
  read xs := if xs.take magic.length = magic then
      ((product byte usize).read (xs.drop magic.length)).bind fun pair =>
        (parse pair.1).map fun h => (h,pair.2)
    else none
  read_encode := by
    intro h rest
    rw [List.append_assoc,List.take_left,ite_eq_left rfl,List.drop_left,
      (product byte usize).read_encode,Option.bind_some,shape]
    rfl

abbrev Part := Blob × Usize × Blob
abbrev Gate := Cipher × Cipher × Cipher
abbrev Body (h : Shape) :=
  Digest × Blob × Vec Part × (Fin h.count → Gate) × Vec Digest × Vec Digest × Blob × Vec Usize

def part : Codec Part := product blob (product usize blob)
def gate : Codec Gate := product cipher (product cipher cipher)

def body (h : Shape) : Codec (Body h) :=
  product digest (product blob (product (vector part)
    (product (fixed gate h.count (Nat.lt_of_le_of_lt h.small (by decide)))
      (product (vector digest) (product (vector digest) (product blob (vector usize)))))))

abbrev Packet := Σ h : Shape, Body h

def codec : Codec Packet where
  encode z := tag.encode z.1 ++ (body z.1).encode z.2
  read xs := (tag.read xs).bind fun a =>
    ((body a.1).read a.2).map fun b => (⟨a.1,b.1⟩,b.2)
  read_encode := by
    rintro ⟨h,b⟩ rest
    rw [List.append_assoc,tag.read_encode,Option.bind_some,(body _).read_encode]
    rfl

def data (z : Packet) : Data z.1.count :=
  let (profile,setup,frames,gates,main,key,header,retries) := z.2
  ⟨profile,setup.val,frames.val.map (fun f => (⟨1,f.1.val,f.2.2.val⟩,f.2.1.val)),
   fun i => ((value (gates i).1,value (gates i).2.1),value (gates i).2.2),
   main.val,key.val,header.val,retries.val.map Fin.val⟩

end FormalProof4FHE.HasteBoots.HayateFixtureWire
