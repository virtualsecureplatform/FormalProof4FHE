module
public import FormalProof4FHE.HasteBoots.NativePBS
public import FormalProof4FHE.HasteBoots.NativeFields

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirConcreteV13Key

open NativeFields (goldilocksModulus Goldilocks)
open NativeBlindRotation (Poly Cipher mul)
noncomputable section

abbrev RingPoly := Poly goldilocksModulus 1024
abbrev Row := Cipher goldilocksModulus 1024
abbrev Key := NativePBS.PublicKey goldilocksModulus 1024 728 8 13

inductive Trit where
  | minus | zero | plus

def ternary : Trit → Goldilocks
  | .minus => -1
  | .zero => 0
  | .plus => 1

/-- Realized sampler outputs. Verification is uniform in these values.
No noise distribution or assumption about decryption is needed here. -/
structure Draw where
  nonce : RingPoly
  noise : RingPoly

structure Coins where
  lwe : Fin 728 → Bool
  ring : Fin 1024 → Trit
  rotation : Fin 728 → Bool → Fin 8 → Draw
  switching : Fin 13 → Draw

def zeroRow (s : RingPoly) (d : Draw) : Row :=
  fun h => if h then mul d.nonce s + d.noise else d.nonce

variable (a : Coins)

def ring : RingPoly := ternary ∘ a.ring

def padded : RingPoly := fun i =>
  if h : i.val < 728 then if a.lwe ⟨i.val,h⟩ then 1 else 0 else 0

def gadget (i : Fin 728) (l : Fin 8) : RingPoly :=
  fun k => if a.lwe i ∧ k = 0 then (2 : Goldilocks) ^ (8*l.val) else 0

/-- In the negative-secret half the gadget is added to the nonce.
In the message half it is added to the body. -/
def blind (i : Fin 728) (h : Bool) (l : Fin 8) : Row :=
  fun b => zeroRow (ring a) (a.rotation i h l) b + if b = h then gadget a i l else 0

def switching (l : Fin 13) : Row :=
  fun b => zeroRow (padded a) (a.switching l) b +
    if b then (fun k => (2 : Goldilocks) ^ (5*l.val) * ring a k) else 0

def generate : Key := ⟨blind a,switching a⟩

theorem padding (i : Fin 1024) (h : 728 ≤ i.val) : padded a i = 0 := by
  simp [padded,Nat.not_lt.mpr h]


end
end FormalProof4FHE.HasteBoots.WhirConcreteV13Key
