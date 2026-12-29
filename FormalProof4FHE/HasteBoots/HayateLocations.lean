module
public import FormalProof4FHE.HasteBoots.HayateCircuit

@[expose] public section
/-!
# Physical row and scalar addresses of both native layouts

The main GKR stacks gate coordinates immediately above the ten
polynomial bits. Switching stacks them above all eleven bits.
An active main half occupies three rows of 2^18 coefficients.
The last stored row is partial. It includes rounds 728 through
767, so storage alone cannot establish zero padding there.

The single Protocol 16 verifier appends the borrow commitments
after the public key. The two batch verifiers append the key last,
including Protocol 17 at one gate.
-/
namespace FormalProof4FHE.HasteBoots.HayateLocations

open HayateGate (Round Padded)
open HayateTransform (Index)
open HayateStack (Layout roundOuter switching)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

inductive Version where
  | fused | prefixed
  deriving DecidableEq

def perGate : Version → ℕ
  | .fused => 66
  | .prefixed => 60

def count (v : Version) (k : ℕ) := perGate v * k + 96
def keyCount (k : ℕ) := 26 * k + 13
def side (b : Bool) : ℕ := if b then 1 else 0

theorem side_le (b : Bool) : side b ≤ 1 := by cases b <;> decide

variable {k e : ℕ} (v : Version) (gate : Fin k) (b : Bool)

def chunk (j : Round) : Fin 3 := ⟨j.val/256,by omega⟩

def inner (j : Padded) (i : Index) : Fin (2^18) :=
  ⟨1024 * (j.val % 256) + i.val,by omega⟩

def coordinate (b : Bool) (i : Index) : Fin (2^11) :=
  ⟨1024 * side b + i.val,by have := side_le b; omega⟩

/-- Logical block in the full table of eight rows. -/
def block (b : Bool) (j : Padded) : Fin 8 :=
  ⟨4 * side b + j.val/256,by have := side_le b; omega⟩

theorem unpack (j : Padded) (i : Index) :
    1024 * (1024 * side b + j.val) + i.val =
      2^18 * (block b j).val + (inner j i).val := by
  simp only [block,inner]
  omega

def stored (duplicate : Bool) (a : Fin 8) : Option ℕ :=
  if a.val%4 < 3 then some ((if duplicate then 0 else 3*(a.val/4)) + a.val%4) else none

theorem full (j : Padded) : stored false (block b j) =
    if j.val < 768 then some (3*side b + j.val/256) else none := by
  simp only [stored,block,Bool.false_eq_true,↓reduceIte]
  have := side_le b
  split_ifs <;> first | rfl | (congr 1; omega)

theorem shared (j : Padded) : stored true (block b j) =
    if j.val < 768 then some (j.val/256) else none := by
  simp only [stored,block,↓reduceIte,zero_add]
  have := side_le b
  split_ifs <;> first | rfl | (congr 1; omega)

theorem duplicate (j : Padded) :
    stored true (block true j) = stored true (block false j) := by rw [shared,shared]

theorem active (j : Round) :
    stored true (block b (HayateGate.slot j)) = some (chunk j).val := by
  rw [shared,ite_eq_left (by simp only [HayateGate.slot]; omega)]
  rfl

def mainRow (slot : Fin (perGate v)) : Fin (count v k) :=
  ⟨perGate v * gate.val + slot.val,by
    have bound := Nat.mul_le_mul_left (perGate v) gate.isLt
    rw [Nat.mul_succ] at bound
    unfold count
    omega⟩

def digit (j : Fin 8) (a : Fin 3) : Fin (count v k) :=
  mainRow v gate ⟨3*(8*side b+j.val)+a.val,by
    have := side_le b
    cases v <;> simp only [perGate] <;> omega⟩

def flagRow (i : Fin 6) : Fin (count v k) :=
  if h : v = .fused ∧ k = 1 then ⟨156+i.val,by
    rw [count,h.1,h.2,perGate]
    omega⟩
  else mainRow v gate ⟨perGate v-6+i.val,by
    cases v <;> simp only [perGate] <;> omega⟩

def flag (a : Fin 3) : Fin (count v k) :=
  flagRow v gate ⟨3*side b+a.val,by have := side_le b; omega⟩

def product (a : Fin 3) : Fin (count v k) :=
  mainRow v gate ⟨48+3*side b+a.val,by
    have := side_le b
    cases v <;> simp only [perGate] <;> omega⟩

def accumulator (a : Fin 3) : Fin (count .fused k) :=
  mainRow .fused gate ⟨54+3*side b+a.val,by
    have := side_le b
    simp only [perGate]
    omega⟩

def publicKey (k : ℕ) (h : Bool) (j : Fin 8) (a : Fin 3) : Fin (count v k) :=
  ⟨(if v = .fused ∧ k = 1 then 60 else perGate v*k) + 6*(8*side h+j.val)+3*side b+a.val,by
    have := side_le b
    have := side_le h
    unfold count
    split
    · rename_i one
      rw [one.1,one.2,perGate]
      omega
    · omega⟩

def keyDigit (j : Fin 13) : Fin (keyCount k) :=
  ⟨26*gate.val+j.val,by unfold keyCount; omega⟩

def increment : Fin (keyCount k) :=
  ⟨26*gate.val+13,by unfold keyCount; omega⟩

def borrow (j : Fin 12) : Fin (keyCount k) :=
  ⟨(if v = .fused ∧ k = 1 then 27 else 26*gate.val+14)+j.val,by
    unfold keyCount
    split <;> omega⟩

def switchingKey (k : ℕ) (j : Fin 13) : Fin (keyCount k) :=
  ⟨(if v = .fused ∧ k = 1 then 14 else 26*k)+j.val,by
    unfold keyCount
    split <;> omega⟩

/-- A scalar position in a stacked GKR table. Its smaller address
    inside one gate splits into a logical block and a row offset. -/
structure Located (p : Layout) (d z g a l : ℕ) : Prop where
  which : (z/2^p.split)%2^p.gates = g
  localIndex : 2^p.split * (z/2^p.split/2^p.gates) + z%2^p.split = 2^d*a + l
  fits : l < 2^d

variable (size : k ≤ 2^e)

def mainIndex (j : Padded) (i : Index) : Fin (2^(20+e+1)) :=
  ⟨1024 * (2^e * (1024 * side b + j.val) + gate.val) + i.val,by
    have bound := Nat.mul_le_mul_left (2^e)
      (show 1024 * side b + j.val + 1 ≤ 2048 by have := side_le b; omega)
    rw [Nat.mul_succ] at bound
    rw [pow_succ,pow_add]
    have hg := gate.isLt.trans_le size
    omega⟩

theorem main (j : Padded) (i : Index) :
    Located (roundOuter e) 18 (mainIndex gate b size j i).val gate.val
      (block b j).val (inner j i).val := by
  have hg := gate.isLt.trans_le size
  have hi := i.isLt
  simp only [mainIndex,roundOuter]
  constructor
  · simp only [show 2^10 = 1024 by rfl,Nat.mul_add_div (by decide : 0 < 1024),
      Nat.div_eq_of_lt hi,add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hg]
  · rw [show 2^10 = 1024 by rfl,Nat.mul_add_div (by decide : 0 < 1024),
      Nat.div_eq_of_lt hi,add_zero,Nat.mul_add_div (by positivity),Nat.div_eq_of_lt hg,
      add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hi,unpack]
  exact (inner j i).isLt

def keyIndex (i : Index) : Fin (2^(10+e+1)) :=
  ⟨2048*gate.val+(coordinate b i).val,by
    have hg := gate.isLt.trans_le size
    have := (coordinate b i).isLt
    rw [show 2^(10+e+1) = 2048*2^e by rw [pow_succ,pow_add]; ring]
    omega⟩

theorem key (i : Index) :
    Located (switching e) 11 (keyIndex gate b size i).val gate.val 0 (coordinate b i).val := by
  have hg := gate.isLt.trans_le size
  have hi : (coordinate b i).val < 2048 := (coordinate b i).isLt
  constructor
  · change (2048*gate.val+(coordinate b i).val)/2048%2^e = gate.val
    rw [Nat.mul_add_div (by decide : 0 < 2048),
      Nat.div_eq_of_lt hi,add_zero,Nat.mod_eq_of_lt hg]
  · change 2048*((2048*gate.val+(coordinate b i).val)/2048/2^e) +
      (2048*gate.val+(coordinate b i).val)%2048 = 2048*0+(coordinate b i).val
    rw [Nat.mul_add_div (by decide : 0 < 2048),
      Nat.div_eq_of_lt hi,add_zero,Nat.div_eq_of_lt hg,Nat.mul_add_mod,Nat.mod_eq_of_lt hi]
  exact hi

end
end FormalProof4FHE.HasteBoots.HayateLocations
