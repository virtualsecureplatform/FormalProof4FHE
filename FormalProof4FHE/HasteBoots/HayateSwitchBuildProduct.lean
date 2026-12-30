module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildRemainder
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePrimeExponent

@[expose] public section
/-! The u128 product passed to reduction is exact for every pair
of u64 words, with no canonicality restriction. -/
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

open ConcreteNTTDiv64Initialization (mulMod)

def modOps : Action
  | 733,[v,s] => rem v s
  | _,_ => none

def times (s x y : V) := Code.evaluate (Code.plain modOps) Code.mulMod 2 [s,x,y]

theorem rem_product (s : State) (x y : Limb) :
    rem (.wide (x.val*y.val % 2^128)) (divisor s) = some (limb (mulMod s x y)) := by
  have fit : x.val*y.val < 2^128 := ConcreteNTTDiv64.product_fits _ _ x.isLt y.isLt
  rw [Nat.mod_eq_of_lt fit]
  exact rem_eq s ⟨_,fit⟩

theorem times_eq (s : State) (x y : Limb) :
    times (divisor s) (limb x) (limb y) = some (limb (mulMod s x y)) := by
  let vm := Code.plain modOps
  let xs := [divisor s,limb x,limb y]
  let m := Code.before vm Code.mulMod 0 xs ()
  have h : Code.invoke vm Code.mulMod 1 xs () =
      Code.resume 0 2 ((rem (.wide (x.val*y.val % 2^128)) (divisor s)).map (·,m)) := rfl
  rw [times,Code.evaluate,Code.eval,Code.invoke_add _ _ 1 1,h,rem_product]
  rfl

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
