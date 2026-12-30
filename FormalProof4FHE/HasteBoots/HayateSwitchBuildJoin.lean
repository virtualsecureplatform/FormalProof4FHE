module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildDigit
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePrimeDivide

@[expose] public section
/-! Verify the u256::MAX initializer, concatenate two limbs using
bitwise OR, and discharge the quotients and remainder casts. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

namespace Build
open NativeFields (goldilocksModulus)
open ConcreteNTTLimbArithmetic (radix Limb)
open ConcreteNTTU256Mul64 (Word multiply)
open ConcreteNTTU256Mul128 (Wide)
open ConcreteNTTDiv64Initialization (State)
open Source.Code (Entry Path Total)

open ConcreteNTTU256Division (step divide)

def number : Bank Unit
  | 31 | 210 => .word 64
  | 193 => .wide (2^128-1)
  | 211 => .word (radix-1)
  | _ => .empty

def literals : VM := ⟨number,fun _ _ _ => none⟩

def maximum := (Code.evaluate literals Code.maximum 1 []).map quad

theorem maximum_eq : maximum = some (digits ConcreteNTTDiv64Initialization.maximum) := rfl

def join (x y : V) := Code.evaluate literals Code.joinDigits 1 [x,y]

theorem join_eq (x : Limb) (y : ℕ) (h : y < radix) :
    join (limb x) (.word y) = some (.wide (x.val+radix*y)) := by
  change some (Cell.wide (x.val ||| ((y <<< 64) % 2^128))) = _
  have fit : y <<< 64 < 2^128 := by
    rw [Nat.shiftLeft_eq]
    exact Nat.mul_lt_mul_of_pos_right h (by decide : 0 < 2^64)
  rw [Nat.mod_eq_of_lt fit,Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt x.isLt,
    Nat.shiftLeft_eq,Nat.mul_comm,Nat.add_comm]

def clipped (x : Limb) : V := .word (x.val % radix)

def window (x : Word) (r : ℕ) : V :=
  .pair (four (clipped x.x0) (clipped x.x1) (clipped x.x2) (clipped x.x3)) (.word (r%radix))

theorem window_eq (x : Word) (r : ℕ) (h : r < radix) :
    window x r = .pair (digits x) (.word r) := by
  rw [window,clipped,clipped,clipped,clipped,Nat.mod_eq_of_lt x.x0.isLt,
    Nat.mod_eq_of_lt x.x1.isLt,Nat.mod_eq_of_lt x.x2.isLt,Nat.mod_eq_of_lt x.x3.isLt,
    Nat.mod_eq_of_lt h]
  rfl

def advance : Action
  | 966,[x,y] => join x y
  | _,_ => none

def divideWide (x d : V) := (Code.evaluate (Code.plain advance) Code.wideDivide 13 [x,d]).map pack

theorem join_prior (x d : Limb) (r : Fin d.val) :
    join (limb x) (.word (r.val % radix)) = some (.wide (x.val+radix*r.val)) := by
  have h := r.isLt.trans d.isLt
  rw [Nat.mod_eq_of_lt h,join_eq _ _ h]

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
