module
public import FormalProof4FHE.HasteBoots.WhirOpeningPayload
public import FormalProof4FHE.HasteBoots.NativeExactCodec
public import FormalProof4FHE.HasteBoots.NativeIndexInputView
public import FormalProof4FHE.HasteBoots.WhirForkVerifier

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirProofBytes
open InputIndexedOracle (Input Byte)
open NativePrefixCodec (Codec product vector fixed usize transport)
open NativeByteCodec (digest)
open NativeRootMessage (Digest)
open WhirMultiProof (Raw Quartic raw)
open WhirPublicRounds (Poly)
open WhirProofProgram (Base)
open WhirProofRounds (Opening)
open WhirProofLoop (Proof)
open WhirGroupSlots (Info)
open WhirForkVerifier (Wire)

abbrev Vec := NativePrefixCodec.Vector
abbrev Index := Fin (2^32)

/-- Goldilocks serde accepts every raw word. Reduction is a separate step. -/
def word : Codec Raw where
  encode := raw
  read input := (NativeIndexInputView.readU64 (input.take 8)).map (fun x => (x,input.drop 8))
  read_encode x rest := by
    have t : (raw x ++ rest).take 8 = raw x := by
      simpa only [WhirMultiProof.raw_len] using List.take_left (l₁ := raw x) (l₂ := rest)
    have d : (raw x ++ rest).drop 8 = rest := by
      simpa only [WhirMultiProof.raw_len] using List.drop_left (l₁ := raw x) (l₂ := rest)
    rw [t,d,raw,NativeIndexInputView.readU64_encode]
    rfl

def index : Codec Index where
  encode i := usize.encode ⟨i.val,by omega⟩
  read input := (usize.read input).bind fun p =>
    if h : p.1.val < 2^32 then some (⟨p.1.val,h⟩,p.2) else none
  read_encode i rest := by
    rw [usize.read_encode,Option.bind_some,dite_eq_left i.isLt]

/-- Single-byte fixed discriminants and the three-round vector header. -/
def tag {A : Type} (b : Byte) (c : Codec A) : Codec A where
  encode x := b :: c.encode x
  read input := match input with
    | [] => none
    | x :: xs => if x = b then c.read xs else none
  read_encode x rest := by simp [c.read_encode]

def scalar := fixed word 4 (by decide)

theorem scalar_eq (x : Quartic) : scalar.encode x = WhirGateWire.scalar x := rfl

def triple : (Quartic × Quartic × Quartic) ≃ Poly where
  toFun x := ![x.1,x.2.1,x.2.2]
  invFun p := (p 0,p 1,p 2)
  left_inv _ := rfl
  right_inv p := by funext i; fin_cases i <;> rfl

def poly := transport (product scalar (product scalar scalar)) triple

theorem poly_eq (p : Poly) :
    poly.encode p = WhirMultiProof.array WhirGateWire.scalar p := by
  change WhirGateWire.scalar (p 0) ++ (WhirGateWire.scalar (p 1) ++ WhirGateWire.scalar (p 2)) = _
  simp [WhirMultiProof.array]

abbrev Path := Vec Digest
abbrev Meta := (Fin 4 → Digest) × (Fin 4 → Index) × (Fin 4 → Index)
abbrev Mask := Digest × Quartic × Vec (Fin 16 → Raw) × Path
abbrev Leaves := (Fin 4 → Vec (Fin 4 → Raw)) × Vec Path
abbrev Ext (k : ℕ) := Vec (Fin (2^k) → Quartic) × Path
abbrev Round (k : ℕ) := Digest × Quartic × Ext 3 × (Fin k → Poly) × NativeUsizeMessage.Usize
abbrev First := Digest × Quartic × (Fin 3 → Poly) × NativeUsizeMessage.Usize
abbrev Rounds := First × Round 3 × Round 1
abbrev End := (Fin 64 → Quartic) × Ext 1 × NativeUsizeMessage.Usize
abbrev Fields := Meta × Mask × (Fin 2 → Poly) × Leaves × Rounds × End

def metadata : Codec Meta := product (fixed digest 4 (by decide))
  (product (fixed index 4 (by decide)) (fixed index 4 (by decide)))
def mask : Codec Mask := tag 1 (product digest (product scalar
  (product (vector (fixed word 16 (by decide))) (vector digest))))
def leaves : Codec Leaves := product (fixed (vector (fixed word 4 (by decide))) 4 (by decide))
  (vector (vector digest))
def ext (k : ℕ) (h : 2^k < 2^64) : Codec (Ext k) :=
  product (vector (fixed scalar (2^k) h)) (vector digest)
def round (k : ℕ) (h : k < 2^64) : Codec (Round k) :=
  product digest (product scalar (product (tag 1 (ext 3 (by decide)))
    (product (fixed poly k h) usize)))
def first : Codec First := product digest (product scalar
  (tag 0 (product (fixed poly 3 (by decide)) usize)))
def rounds : Codec Rounds := tag 3 (product first
  (product (round 3 (by decide)) (round 1 (by decide))))
def finish : Codec End := product (fixed scalar 64 (by decide))
  (product (tag 1 (ext 1 (by decide))) usize)

/-- SharedMultiRootProof for the masked four-root profile. -/
def codec : Codec Fields := product metadata (product mask
  (product (fixed poly 2 (by decide)) (product leaves (product rounds finish))))

def opening {k : ℕ} (a : Ext k) : Opening k := ⟨a.1.val,a.2.val⟩

def proof (a : Fields) : Proof :=
  let (_,m,initial,cols,(x,y,z),last) := a
  ⟨⟨initial,x.1,x.2.1,x.2.2.2⟩,
   ⟨x.2.2.1,y.1,y.2.1,y.2.2.2.2⟩,
   ⟨y.2.2.2.1,z.1,z.2.1,z.2.2.2.2⟩,z.2.2.2.1,
   ⟨fun r => (cols.1 r).val,m.2.2.1.val,cols.2.val.map Subtype.val,m.2.2.2.val⟩,
   opening y.2.2.1,opening z.2.2.1,⟨last.1,last.2.2,opening last.2.1⟩⟩

def groups (a : Fields) : Info :=
  fun i => ⟨a.1.1 i,a.1.2.1 i,a.1.2.2 i⟩

def install {k : ℕ} (w : Wire k) (a : Fields) : Wire k :=
  { w with groups := groups a, root := a.2.1.1, mask := a.2.1.2.1, proof := proof a }

theorem read_prefix (a : Fields) (tail : Input) :
    codec.read (codec.encode a ++ tail) = some (a,tail) :=
  codec.read_encode _ _

theorem exact_read (bytes : Input) (a : Fields) :
    NativeExactCodec.read codec bytes = some a ↔ codec.encode a = bytes :=
  NativeExactCodec.read_iff _ _ _

end FormalProof4FHE.HasteBoots.WhirProofBytes
