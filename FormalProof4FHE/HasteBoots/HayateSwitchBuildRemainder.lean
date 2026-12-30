module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildCarry
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePrimeDiv

@[expose] public section
/-! Run the two multiply chains, one wrapping sum and high product
that implement Div64::rem_u128. The inputs may be any 128-bit word
and any stored divider. -/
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

open ConcreteNTTU256Mul128 (low high shift64 wrappingMultiply)
open ConcreteNTTDiv64Initialization (remainder)

def multi : Action
  | 864,[x,y] => fullPlus x y
  | 833,[x,y] => wideTimes x y
  | _,_ => none

def wrapPlus (x y : V) := Code.evaluate (Code.plain multi) Code.wrapWidePlus 2 [x,y]
def top (x y : V) := Code.evaluate (Code.plain multi) Code.fullProduct 2 [x,y]

theorem wrapPlus_eq (x y : Word) :
    wrapPlus (digits x) (digits y) = some (digits (ConcreteNTTU256Add.add x y).1) := by
  let vm := Code.plain multi
  let xs := [digits x,digits y]
  let m := Code.before vm Code.wrapWidePlus 0 xs ()
  have h : Code.invoke vm Code.wrapWidePlus 1 xs () =
      Code.resume 3 2 ((fullPlus (digits x) (digits y)).map (·,m)) := rfl
  rw [wrapPlus,Code.evaluate,Code.eval,Code.invoke_add _ _ 1 1,h,fullPlus_eq]
  rfl

theorem top_eq (x : Word) (y : Limb) :
    top (digits x) (limb y) = some (limb (multiply x y).2) := by
  let vm := Code.plain multi
  let xs := [digits x,limb y]
  let m := Code.before vm Code.fullProduct 0 xs ()
  have h : Code.invoke vm Code.fullProduct 1 xs () =
      Code.resume 3 2 ((wideTimes (digits x) (limb y)).map (·,m)) := rfl
  rw [top,Code.evaluate,Code.eval,Code.invoke_add _ _ 1 1,h,wideTimes_eq]
  rfl

def mulOps : Action
  | 833,[x,y] => wideTimes x y
  | 834,[x,y] => wrapPlus x (quad y)
  | _,_ => none

def wrapTimes (x y : V) := Code.evaluate (Code.plain mulOps) Code.wrapWideMul 4 [x,y]

theorem wrapTimes_eq (x : Word) (y : Wide) :
    wrapTimes (digits x) (wide y) = some (digits (wrappingMultiply x y)) := by
  let vm := Code.plain mulOps
  let p := Code.wrapWideMul
  let xs := [digits x,wide y]
  let m0 := Code.args xs ()
  let a := multiply x (low y)
  let b := multiply x (high y)
  let u0 := (Entry.mk 0 [] ()).before vm p m0.slots 0
  let m1 := u0.write 4 (.pair (digits a.1) (limb a.2))
  have h1 : Code.invoke vm p 1 xs () = .atBlock 2 m1 := by
    change Code.resume 4 2 ((wideTimes (digits x) (limb (low y))).map (·,u0)) = _
    rw [wideTimes_eq]
    rfl
  let u1 := (Entry.mk 2 [] ()).before vm p m1.slots 0
  let m2 := u1.write 9 (.pair (digits b.1) (limb b.2))
  have h2 : Code.invoke vm p 2 xs () = .atBlock 4 m2 := by
    rw [Code.invoke_add _ _ 1 1,h1]
    change Code.resume 9 4 ((wideTimes (digits x) (.word ((y.val >>> 64) % radix))).map (·,u1)) = _
    rw [Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt (show y.val / 2^64 < radix from (high y).isLt)]
    exact congrArg (fun z : Option V => Code.resume 9 4 (z.map (·,u1))) (wideTimes_eq x (high y))
  let u2 := (Entry.mk 4 [] ()).before vm p m2.slots 0
  let m3 := u2.write 0 (digits (wrappingMultiply x y))
  have h3 : Code.invoke vm p 3 xs () = .atBlock 6 m3 := by
    rw [Code.invoke_add _ _ 2 1,h2]
    change Code.resume 0 6 ((wrapPlus (digits a.1) (digits (shift64 b.1))).map (·,u2)) = _
    rw [wrapPlus_eq]
    rfl
  rw [wrapTimes,Code.evaluate,Code.eval,Code.invoke_add _ _ 3 1,h3]
  rfl

def remOps : Action
  | 804,[x,y] => wrapTimes x y
  | 805,[x,y] => top x y
  | _,_ => none

def rem (y s : V) := Code.evaluate (Code.plain remOps) Code.divRem 3 [y,s]
def readDivisor (s : V) := Code.evaluate (Code.plain remOps) Code.getDivisor 1 [s]

theorem rem_eq (s : State) (y : Wide) :
    rem (wide y) (divisor s) = some (limb (remainder s y)) := by
  let vm := Code.plain remOps
  let p := Code.divRem
  let xs := [wide y,divisor s]
  let m0 := Code.args xs ()
  let a := wrappingMultiply s.doubleReciprocal y
  let u0 := (Entry.mk 0 [] ()).before vm p m0.slots 0
  let m1 := u0.write 3 (digits a)
  have h1 : Code.invoke vm p 1 xs () = .atBlock 2 m1 := by
    change Code.resume 3 2 ((wrapTimes (digits s.doubleReciprocal) (wide y)).map (·,u0)) = _
    rw [wrapTimes_eq]
    rfl
  let u1 := (Entry.mk 2 [] ()).before vm p m1.slots 0
  let m2 := u1.write 0 (limb (remainder s y))
  have h2 : Code.invoke vm p 2 xs () = .atBlock 4 m2 := by
    rw [Code.invoke_add _ _ 1 1,h1]
    change Code.resume 0 4 ((top (digits a) (limb s.divisor)).map (·,u1)) = _
    rw [top_eq]
    rfl
  rw [rem,Code.evaluate,Code.eval,Code.invoke_add _ _ 2 1,h2]
  rfl

theorem readDivisor_eq (s : State) : readDivisor (divisor s) = some (limb s.divisor) := rfl

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
