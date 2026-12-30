module
public import FormalProof4FHE.HasteBoots.HayateGoldVectorLane

@[expose] public section
/-! Split and reassemble a u64 in two 32-bit halves. The low half
of each input to mul_epu32 is taken before multiplication. -/
namespace FormalProof4FHE.HasteBoots.HayateGoldSix.Simd

open NativeFields NativeFieldRepresentation NativeGoldArithmetic
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

def low32 (a : U) := a.val % 2^32
def high32 (a : U) := a.val / 2^32

theorem low_lt (a : U) : low32 a < 2^32 := Nat.mod_lt _ (by decide)
theorem high_lt (a : U) : high32 a < 2^32 := by
  have h := a.isLt
  unfold high32
  omega

theorem low_high (a : U) : low32 a + 2^32 * high32 a = a.val :=
  Nat.mod_add_div _ _

theorem shr_val (a : U) : (shr a).val = high32 a := by
  change (a.val >>> 32) % 2^64 = high32 a
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt ((high_lt a).trans (by decide : 2^32 < 2^64))

theorem shr_low (a : U) : low32 (shr a) = high32 a := by
  rw [low32,shr_val,Nat.mod_eq_of_lt (high_lt a)]

theorem shl_val (a : U) : (shl a).val = 2^32 * low32 a := by
  change (a.val <<< 32) % 2^64 = 2^32 * (a.val % 2^32)
  rw [Nat.shiftLeft_eq]
  omega

theorem and_val (a : U) : (bitAnd a eps).val = low32 a := by
  change (a.val &&& (2^32-1)) % 2^64 = low32 a
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt ((low_lt a).trans (by decide : 2^32 < 2^64))

theorem joined (a b : U) :
    (bitOr (bitAnd a eps) (shl b)).val = low32 a + 2^32 * low32 b := by
  change ((bitAnd a eps).val ||| (shl b).val) % 2^64 = _
  rw [and_val,shl_val,Nat.or_comm,← Nat.two_pow_add_eq_or_of_lt (low_lt a),Nat.add_comm]
  exact Nat.mod_eq_of_lt (by have h := low_lt a; have k := low_lt b; omega)

theorem mul32_val (a b : U) : (mul32 a b).val = low32 a * low32 b := by
  have h := Nat.mul_lt_mul_of_lt_of_lt (low_lt a) (low_lt b)
  exact Nat.mod_eq_of_lt (show low32 a * low32 b < 2^64 from h)

theorem product_bound {x y : ℕ} (hx : x < 2^32) (hy : y < 2^32) :
    x*y ≤ 18446744065119617025 :=
  Nat.mul_le_mul (show x ≤ 4294967295 by omega) (show y ≤ 4294967295 by omega)

theorem combine (a b : U) :
    low32 a * low32 b + 2^32 * (low32 a * high32 b + high32 a * low32 b) +
      2^64 * (high32 a * high32 b) = a.val * b.val := by
  conv => rhs; rw [← low_high a,← low_high b]
  ring

end
end FormalProof4FHE.HasteBoots.HayateGoldSix.Simd
