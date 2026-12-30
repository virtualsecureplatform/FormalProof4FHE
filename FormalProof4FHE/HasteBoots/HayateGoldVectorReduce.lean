module
public import FormalProof4FHE.HasteBoots.HayateGoldVectorCarry

@[expose] public section
/-! Vector reductions of two or three words. Only the low 32 bits
of each factor enter mul_epu32. The high accumulator contributes
−2³² times its value in the Goldilocks field. -/
namespace FormalProof4FHE.HasteBoots.HayateGoldSix.Simd

open NativeFields NativeFieldRepresentation NativeGoldArithmetic
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

def borrow (lo hi : U) : U :=
  maskSub (minus lo hi) (lt lo hi) (minus lo hi) eps

def reduceTwo (lo hi : U) : U :=
  addition (borrow lo (shr hi)) (mul32 (bitAnd hi eps) eps)

def times (a b : U) : U :=
  reduceTwo (product a b).1 (product a b).2

def reduceThree (v : Triple) : U :=
  canon (subtraction (reduceTwo v.1 v.2.1) (shl v.2.2))

theorem borrow_nats (a b : ℕ) (ha : a < 2^64) (hb : b < 2^32) :
    let s := (a+2^64-b) % 2^64
    let c := if a < b then 4294967295 else 0
    let t := (s+2^64-c) % 2^64
    (if a < b then (s+2^64-4294967295) % 2^64 else s) =
    if s < c then t-4294967295 else t := by
  dsimp only
  split_ifs <;> omega

theorem borrow_eq (a b : U) (ltb : b.val < 2^32) : borrow a b = sub a b := by
  refine Fin.ext ((maskSub_lt (minus a b) a b (minus a b) eps).trans ?_)
  rewrite [minus_val,eps_eq]
  exact borrow_nats a.val b.val a.isLt ltb

theorem twiddle (a : U) : (mul32 (bitAnd a eps) eps).val = low32 a * 4294967295 := by
  rw [mul32_val,low32,and_val,Nat.mod_eq_of_lt (low_lt a)]
  rfl

theorem reduceTwo_value (x y : U) :
    goldValue (reduceTwo x y) = (↑(x.val + 2^64 * y.val : ℕ) : Goldilocks) := by
  rw [reduceTwo,addition_eq,add_value,borrow_eq x _ (by rw [shr_val]; exact high_lt _),
    sub_value,goldValue,goldValue,goldValue,twiddle,shr_val]
  have radix : ((2^64 : ℕ) : Goldilocks) = ((4294967295 : ℕ) : Goldilocks) := by decide +kernel
  have corr : ((2^32 : ℕ) : Goldilocks) * ((4294967295 : ℕ) : Goldilocks) = -1 := by
    decide +kernel
  rw [← low_high y]
  simp only [Nat.cast_add,Nat.cast_mul,radix]
  linear_combination -(high32 y : Goldilocks) * corr

theorem times_value (x y : U) :
    goldValue (times x y) = goldValue x * goldValue y := by
  rw [times,reduceTwo_value,product_exact,Nat.cast_mul]
  rfl

theorem reduceThree_value (x : Triple) (fit : amount x < 2^159) :
    goldValue (reduceThree x) = (amount x : Goldilocks) := by
  have eq : ((2^128 : ℕ) : Goldilocks) = -((2^32 : ℕ) : Goldilocks) := by decide +kernel
  have top : x.2.2.val < 2^31 := by unfold amount at fit; omega
  rw [reduceThree,canon_value,subtraction_eq,sub_value,reduceTwo_value,goldValue,shl_val,
    low32,Nat.mod_eq_of_lt (by omega : x.2.2.val < 2^32),amount]
  simp only [Nat.cast_add,Nat.cast_mul,eq]
  ring

end
end FormalProof4FHE.HasteBoots.HayateGoldSix.Simd
