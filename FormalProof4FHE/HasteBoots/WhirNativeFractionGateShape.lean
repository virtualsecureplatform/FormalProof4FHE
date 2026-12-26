module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionEmptyGates
public import FormalProof4FHE.HasteBoots.WhirHonestNativeJob
public import FormalProof4FHE.HasteBoots.WhirNativeTableLayout

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionGateShape
open WhirGateLayout (Expr Gate)
open WhirOtp (block scaled)
open WhirMultiProof (extValue)
open WhirGoldFour (K basis)
noncomputable section

structure Addresses where
  a : ℕ
  b : ℕ
  out : ℕ

def operand (off : ℕ) : Expr := ⟨0,scaled (-1) (block off)⟩

def pair (x : Addresses) : Gate := ⟨operand x.a,operand x.b,x.out⟩

def top (first pads i j : ℕ) : Addresses :=
  let x := first + 28*i
  let l := if j = 3 then 5 else j
  let r := if j = 1 then 2 else if j < 3 then 3 else if j = 3 then 6 else 5
  ⟨x+4*l,x+4*r,pads+20*i+4*j⟩

def inner (first i j : ℕ) : Addresses :=
  let x := first + 28*i
  ⟨x+4*j,x+4*(if j = 1 then 2 else 3),x+16+4*j⟩

def addresses (i : ℕ) : Option Addresses :=
  if i < 90 then some (top 4138 4642 (i/5) (i%5))
  else if i < 1170 then some (inner 5002 ((i-90)/3) ((i-90)%3))
  else if i < 1235 then some (top 22463 22827 ((i-1170)/5) ((i-1170)%5))
  else if i < 1625 then some (inner 23087 ((i-1235)/3) ((i-1235)%3))
  else none

/-- Initial template only. The later prover installs the received values. -/
def entry (i : ℕ) : Gate :=
  match addresses i with
  | some x => pair x
  | none => ⟨⟨0,[]⟩,⟨0,[]⟩,4*i⟩

theorem zeroWord : extValue 0 = 0 := by
  have z : (fun j : Fin 4 => WhirMultiProof.baseValue ((0 : WhirMultiProof.Quartic) j)) = 0 := by
    funext i
    change ((0 : ℕ) : NativeFields.Goldilocks) = 0
    exact Nat.cast_zero
  rw [extValue,z,map_zero]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionGateShape
