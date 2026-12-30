module
public import FormalProof4FHE.HasteBoots.ConcreteNTTGoldTable
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePrimeWidePlus
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePrimeWideMul
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePath

@[expose] public section
/-! Word representations at the constructor boundary. The arithmetic
helpers below execute the same typed release blocks as the verifier. -/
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

abbrev V := Cell Unit
abbrev Action := ℕ → List V → Option V
abbrev VM := Machine Unit Unit
abbrev Frame := Entry Unit Unit

def limb (x : Limb) : V := .word x.val
def wide (x : Wide) : V := .wide x.val

def fields (xs : List V) : V := .data 0 (fun i => xs[i]?.getD .empty)
def triple (x y z : V) := fields [x,y,z]
def four (a b c d : V) := fields [a,b,c,d]
def digits (x : Word) := four (limb x.x0) (limb x.x1) (limb x.x2) (limb x.x3)
def divisor (s : State) := triple (digits s.doubleReciprocal) (wide s.singleReciprocal) (limb s.divisor)

def pair (x : V) : V := .pair (x.field 0) (x.field 1)
def quad (x : V) := four (x.field 0) (x.field 1) (x.field 2) (x.field 3)
def pack (x : V) : V := .pair (quad (x.field 0)) (x.field 1)

def carry : Action
  | 519,[.word a,.word b] => some (.pair (.word ((a+b)%radix)) (.flag (decide (radix ≤ a+b))))
  | _,_ => none

def adc (x y c : V) :=
  (Code.evaluate (Code.plain carry) Code.adc 3 [x,y,c]).map pair

def mulCarry (x y c : V) :=
  (Code.evaluate (Code.plain carry) Code.mulCarry 1 [x,y,c]).map pair

theorem adc_eq (x y : Limb) (c : Bool) :
    adc (limb x) (limb y) (.flag c) =
      some (.pair (limb (ConcreteNTTLimbAdd.adc x y c).1)
        (.flag (ConcreteNTTLimbAdd.adc x y c).2)) := by
  cases c <;> rfl

theorem mulCarry_eq (x y c : Limb) :
    mulCarry (limb x) (limb y) (limb c) =
      some (.pair (limb (ConcreteNTTLimbArithmetic.mulCarry x y c).1)
        (limb (ConcreteNTTLimbArithmetic.mulCarry x y c).2)) := by
  let r := ((x.val*y.val % 2^128)+c.val) % 2^128
  change some (Cell.pair (.word (r % radix)) (.word ((r >>> 64) % radix))) = _
  have h : x.val*y.val+c.val < 2^128 := ConcreteNTTLimbArithmetic.multiply_add_fits x y c
  have fit : x.val*y.val < 2^128 := by omega
  have high : (x.val*y.val+c.val)/2^64 < radix :=
    (ConcreteNTTLimbArithmetic.mulCarry x y c).2.isLt
  rw [show r = x.val*y.val+c.val by
    unfold r
    rw [Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt h],Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt high]
  rfl

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
