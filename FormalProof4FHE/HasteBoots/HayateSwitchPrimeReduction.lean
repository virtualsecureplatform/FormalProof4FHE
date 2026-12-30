module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeLinear

@[expose] public section
/-! Split the high word into two 32-bit pieces. Subtract its top
half with a conditional correction and form the middle contribution.
The last mask performs the same single subtraction as scalar reduction. -/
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

open NativeGoldArithmetic (WideWord low highHigh highLow mulWide)
open NativeGoldSolinas (raw low2 product reduceRaw)

namespace Reduce
abbrev Big := Fin 4 → WideWord

def full (x y : Pack) : Big := fun i => mulWide (raw (x i)) (raw (y i))
def lo (z : Big) : Quad := fun i => low (z i)
def hi (z : Big) : Quad := fun i => (z i).val / 2^64
def mid (z : Big) : Quad := fun i => highLow (z i)
def top (z : Big) : Quad := fun i => highHigh (z i)
def first (z : Big) : Quad := fun i => low2 (z i)
def second (z : Big) : Quad := fun i => product (z i)
def partialSum (z : Big) : Quad := fun i => add64 (first z i) (second z i)
def final (z : Big) : Quad := fun i => reduceRaw (z i)
def modulus : Quad := splat goldilocksModulus

theorem middle (x : WideWord) :
    (x.val / 2^64) &&& 0xffffffff = highLow x := Wide.mask _

theorem upper (x : WideWord) :
    shr32 ((x.val / 2^64) &&& 0xffffffff00000000) = highHigh x := by
  rw [shr32,Nat.shiftRight_eq_div_pow,Nat.and_div_two_pow]
  have lt : x.val / 2^64 / 2^32 < 2^32 := by have := x.isLt; omega
  exact Nat.and_two_pow_sub_one_of_lt_two_pow lt

theorem valid_top (z : Big) : valid (top z) := by
  intro i
  change (z i).val / 2^64 / 2^32 < 2^64
  have := (z i).isLt
  omega

theorem corrected (z : Big) :
    choose (comparison (top z) (lo z))
      (fun i => add64 (sub64 (lo z i) (top z i)) goldilocksModulus)
      (fun i => sub64 (lo z i) (top z i)) = first z := by
  have h : valid (lo z) := fun _ => Nat.mod_lt _ (by decide)
  rw [comparison_eq _ _ (valid_top _) h]
  funext i
  rw [choose,ltMask]
  by_cases h : lo z i < top z i
  · rw [decide_eq_true h,ite_eq_left rfl]
    unfold lo top at h
    rw [first,low2,ite_eq_left h]
    rfl
  · rw [decide_eq_false h,ite_eq_right (by decide)]
    unfold lo top at h
    rw [first,low2,ite_eq_right h]
    rfl

theorem middle_term (x : WideWord) :
    sub64 (shl32 (highLow x)) (highLow x) = product x := by
  have h : highLow x < 2^32 := Nat.mod_lt _ (by decide)
  change sub64 (shl32 (highLow x)) (highLow x) = highLow x * 2^32 - highLow x
  rw [sub64,shl32,Nat.shiftLeft_eq]
  omega

theorem valid_second (z : Big) : valid (second z) := by
  intro i
  rw [second,← middle_term]
  exact Nat.mod_lt _ (by decide)

theorem valid_sum (z : Big) : valid (partialSum z) := fun _ => Nat.mod_lt _ (by decide)

def keep (z : Big) : Mask := fun i =>
  !(comparison (second z) (partialSum z) i) && comparison modulus (partialSum z) i

theorem last (z : Big) :
    choose (keep z) (partialSum z) (fun i => sub64 (partialSum z i) goldilocksModulus) =
      final z := by
  have h : valid modulus := fun _ => (by decide : goldilocksModulus < 2^64)
  funext i
  rw [choose,keep,comparison_eq _ _ h (valid_sum z),
    comparison_eq _ _ (valid_second z) (valid_sum z)]
  change (if ((!decide (partialSum z i < second z i)) &&
      decide (partialSum z i < goldilocksModulus)) then
    partialSum z i else sub64 (partialSum z i) goldilocksModulus) =
    if partialSum z i < second z i ∨ goldilocksModulus ≤ partialSum z i then
      sub64 (partialSum z i) goldilocksModulus else partialSum z i
  by_cases h₁ : partialSum z i < second z i
  · rw [decide_eq_true h₁,Bool.not_true,Bool.false_and,ite_eq_right (by decide),ite_eq_left (Or.inl h₁)]
  rw [decide_eq_false h₁,Bool.not_false,Bool.true_and]
  by_cases h₂ : partialSum z i < goldilocksModulus
  · rw [decide_eq_true h₂,ite_eq_left rfl,ite_eq_right (by omega)]
  · rw [decide_eq_false h₂,ite_eq_right (by decide),ite_eq_left (Or.inr (by omega))]

end Reduce

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
