module
public import FormalProof4FHE.HasteBoots.HayateSwitchNativeInput
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePrimeOps
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePrimeSelect

@[expose] public section
/-! Bit-level contracts at the AVX2 intrinsics. Comparison masks
have all bits set or all clear in each 64-bit lane, so a byte blend
selects a complete lane. The four lanes retain their register order. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

namespace Prime
open NativeFields (goldilocksModulus)
open NativeFieldRepresentation (GoldWord)
open NativeGoldSolinas (Word)
open Source.Code (Entry Path Total)

abbrev Quad := Fin 4 → ℕ
abbrev Mask := Fin 4 → Bool
abbrev Pack := Fin 4 → Word

inductive Data where
  | quad (x : Quad)
  | mask (x : Mask)

abbrev V := Cell Data
abbrev VM := Machine Data Unit
abbrev M := Locals Data Unit
abbrev Frame := Entry Data Unit
abbrev Action := ℕ → List V → Option V

def reg (x : Quad) : V := .custom (.quad x)
def flags (x : Mask) : V := .custom (.mask x)
def splat (x : ℕ) : Quad := fun _ => x
def bits (x : Pack) : Quad := fun i => (x i).val

def add64 (x y : ℕ) := (x+y) % 2^64
def sub64 (x y : ℕ) := (x+2^64-y) % 2^64
def shl32 (x : ℕ) := (x <<< 32) % 2^64
def shr32 (x : ℕ) := x >>> 32

def signed (x : ℕ) : ℤ := if x < 2^63 then x else (x : ℤ) - 2^64
def ltMask (x y : Quad) : Mask := fun i => decide (x i < y i)

theorem xor_top {x : ℕ} (h : x < 2^64) :
    signed (x ^^^ 2^63) = (x : ℤ) - 2^63 := by
  have lo := Nat.xor_mod_two_pow (a := x) (b := 2^63) (n := 63)
  have hi := Nat.xor_div_two_pow (a := x) (b := 2^63) (n := 63)
  rw [Nat.mod_self,Nat.xor_zero] at lo
  rw [Nat.div_self (by decide)] at hi
  unfold signed
  by_cases e : x / 2^63 = 0
  · rw [e,show 0 ^^^ (1:ℕ) = 1 by rfl] at hi
    split <;> omega
  · rw [show x / 2^63 = 1 by omega,show 1 ^^^ (1:ℕ) = 0 by rfl] at hi
    split <;> omega

def valid (x : Quad) := ∀ i, x i < 2^64

theorem valid_bits (x : Pack) : valid (bits x) :=
  fun i => (x i).isLt.trans (by decide)

theorem biased (x y : Quad) (hx : valid x) (hy : valid y) :
    (fun i => decide (signed (x i ^^^ 2^63) > signed (y i ^^^ 2^63))) = ltMask y x := by
  funext i
  rw [xor_top (hx i),xor_top (hy i),ltMask]
  congr 1
  exact propext (by omega)

def choose (f : Mask) (x y : Quad) : Quad := fun i => if f i then x i else y i

def intrinsics : Action
  | 838,[_,.word x] => some (reg (splat x))
  | 842,[_,.custom (.quad x),.custom (.quad y)] => some (reg fun i => add64 (x i) (y i))
  | 846,[_,.custom (.quad x),.custom (.quad y)] => some (reg fun i => sub64 (x i) (y i))
  | 843,[_,.custom (.quad x),.custom (.quad y)] => some (reg fun i => x i &&& y i)
  | 887,[_,.custom (.quad x),.custom (.quad y)] => some (reg fun i => x i ^^^ y i)
  | 901,[_,.custom (.mask x),.custom (.mask y)] => some (flags fun i => !x i && y i)
  | 889,[_,.custom (.quad x),.custom (.quad y)] =>
    some (flags fun i => decide (signed (x i) > signed (y i)))
  | 869,[_,.custom (.quad x),.custom (.quad y),.custom (.mask f)] => some (reg (choose f y x))
  | 841,[_,.custom (.quad x)] => some (reg fun i => shr32 (x i))
  | 844,[_,.custom (.quad x)] => some (reg fun i => shl32 (x i))
  | _,_ => none

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
