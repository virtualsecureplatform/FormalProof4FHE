module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeBits

@[expose] public section
/-! Evaluate the pulp wrappers, including their cast branches and
operand order. The unsigned comparison biases both operands by flipping
the top bit before calling the signed intrinsic. -/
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

def basic (p : Body) (fuel : ℕ) (xs : List V) := Code.evaluate (Code.plain intrinsics) p fuel xs

def wrapping (id : ℕ) (xs : List V) : Option V :=
  match id with
  | 808 => basic Code.avxPlus 7 xs
  | 809 => basic Code.avxMinus 7 xs
  | 865 => basic Code.avxXor 7 xs
  | 876 => basic Code.avxAnd 7 xs
  | 879 => basic Code.avxAndNot 7 xs
  | 867 => basic Code.avxSigned 7 xs
  | 848 => basic Code.avxSplat 3 xs
  | 878 => basic Code.avxLeft 5 xs
  | 877 => basic Code.avxRight 5 xs
  | 836 => basic Code.avxBlend 9 xs
  | _ => none

theorem plus_eq (s : V) (x y : Quad) :
    wrapping 808 [s,reg x,reg y] = some (reg (fun i => add64 (x i) (y i))) := rfl

theorem minus_eq (s : V) (x y : Quad) :
    wrapping 809 [s,reg x,reg y] = some (reg (fun i => sub64 (x i) (y i))) := rfl

theorem xor_eq (s : V) (x y : Quad) :
    wrapping 865 [s,reg x,reg y] = some (reg (fun i => x i ^^^ y i)) := rfl

theorem masked_eq (s : V) (x y : Quad) :
    wrapping 876 [s,reg x,reg y] = some (reg (fun i => x i &&& y i)) := rfl

theorem andnot_eq (s : V) (x y : Mask) :
    wrapping 879 [s,flags x,flags y] = some (flags (fun i => !x i && y i)) := rfl

theorem signedGT_eq (s : V) (x y : Quad) :
    wrapping 867 [s,reg x,reg y] = some (flags (fun i => decide (signed (x i) > signed (y i)))) := rfl

theorem broadcast_eq (s : V) (x : ℕ) :
    wrapping 848 [s,.word x] = some (reg (splat x)) := rfl

theorem left_eq (s : V) (x : Quad) :
    wrapping 878 [s,reg x] = some (reg (fun i => shl32 (x i))) := rfl

theorem right_eq (s : V) (x : Quad) :
    wrapping 877 [s,reg x] = some (reg (fun i => shr32 (x i))) := rfl

theorem blend_eq (s : V) (f : Mask) (x y : Quad) :
    wrapping 836 [s,flags f,reg x,reg y] = some (reg (choose f x y)) := rfl

def greater (xs : List V) := Code.evaluate (Code.plain wrapping) Code.avxGreater 9 xs

theorem greater_bits (s : V) (x y : Quad) :
    greater [s,reg x,reg y] = some
      (flags (fun i => decide (signed (x i ^^^ 2^63) > signed (y i ^^^ 2^63)))) := rfl

theorem greater_eq (s : V) (x y : Quad) (hx : valid x) (hy : valid y) :
    greater [s,reg x,reg y] = some (flags (ltMask y x)) := by
  rw [greater_bits,biased _ _ hx hy]

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
