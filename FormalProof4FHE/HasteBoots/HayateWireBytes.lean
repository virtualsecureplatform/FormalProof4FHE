module
public import FormalProof4FHE.HasteBoots.HayateWireFrames

@[expose] public section
/-!
# Canonical bytes for the public wired program and gate ciphertexts

This is the standard bincode encoding of the two in-memory values
used by the wired verifier. The program is a public input. It does
not need to be repeated inside the proof.
-/
namespace FormalProof4FHE.HasteBoots.HayateWireBytes

open InputIndexedOracle (Input)
open NativeUsizeMessage (Usize)
open NativePrefixCodec (Codec product transport fixed usize)
open NativeExactCodec (read read_iff)
open HayateStatementWords (Key Cipher cipher)
open HayateWireSelectors (Ref Program)
open HayateParentBytes (Primary Secondary)
open HayateLocations (Version)
open HayateWireFrames (accept transfers)
open HayatePublicClaim (normal recorded validated repeated)
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000

def tag : Codec Bool where
  encode b := [if b then 1 else 0]
  read
    | [] => none
    | b :: tail =>
      if b = 0 then some (false,tail)
      else if b = 1 then some (true,tail) else none
  read_encode b _ := by cases b <;> rfl

def reference : Codec Ref := product tag usize

theorem input (u : Usize) : reference.encode (false,u) = 0 :: usize.encode u := rfl
theorem gate (u : Usize) : reference.encode (true,u) = 1 :: usize.encode u := rfl

theorem invalid {b : InputIndexedOracle.Byte} (h : 1 < b.val) (xs : Input) :
    reference.read (b :: xs) = none := by
  have zero : b ≠ 0 := by intro e; subst b; exact absurd h (by decide)
  have one : b ≠ 1 := by intro e; subst b; exact absurd h (by decide)
  simp [reference,product,tag,zero,one]

variable {i k o : ℕ} {v : Version}
    (hi : i < 2^64) (hk : k < 2^64) (ho : o < 2^64)

def program : Codec (Program i k o) :=
  transport (product (fixed cipher i hi)
    (product (fixed (product reference reference) k hk)
      (product (fixed usize o ho) (fixed cipher o ho)))) {
    toFun a := ⟨a.1,a.2.1,a.2.2.1,a.2.2.2⟩
    invFun p := (p.inputs,p.gates,p.indices,p.outputs)
    left_inv _ := rfl
    right_inv _ := rfl
  }

def pair : Codec (Program i k o × (Fin k → Cipher)) :=
  product (program hi hk ho) (fixed cipher k hk)

def check (x : Primary v k) (y : Secondary v k) (data : Input) :=
  match read (pair hi hk ho) data with
  | some (p,w) => accept p w x y
  | none => false

theorem checked (x : Primary v k) (y : Secondary v k) (data : Input) (key : Key) :
    check hi hk ho x y data = true ↔
      ∃ (p : Program i k o) (w : Fin k → Cipher), (pair hi hk ho).encode (p,w) = data ∧
        ∃ h : p.Valid, let sub := p.submit h key w (transfers x)
          sub.matched ∧ validated x ∧ repeated x y ∧
          recorded key x = normal v sub.batch := by
  unfold check
  constructor
  · cases eq : read (pair hi hk ho) data with
    | none => simp
    | some u =>
      obtain ⟨p,w⟩ := u
      exact fun ok => ⟨p,w,(read_iff ..).mp eq,(HayateWireFrames.accepted p w x y key).mp ok⟩
  rintro ⟨p,w,eq,ok⟩
  rw [(read_iff ..).mpr eq]
  exact (HayateWireFrames.accepted p w x y key).mpr ok

end FormalProof4FHE.HasteBoots.HayateWireBytes
