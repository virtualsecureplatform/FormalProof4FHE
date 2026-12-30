module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeWrappers

@[expose] public section
/-! The shuffle swaps the two 32-bit halves of each 64-bit lane.
Four unsigned half products suffice for the exact high and low words
of the product. The two middle sums contribute separate carries. -/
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

namespace Wide

def swap (a : ℕ) := a / 2^32 + (a % 2^32)*2^32
def small (a b : ℕ) := (a % 2^32) * (b % 2^32)

def lo (ll lh hl : ℕ) := add64 (shl32 (add64 lh hl)) ll

def hi (ll lh hl hh : ℕ) :=
  let tmp := add64 lh (shr32 ll)
  let mid := add64 hl (tmp &&& 0xffffffff)
  add64 (add64 hh (shr32 tmp)) (shr32 mid)

def low (x y : ℕ) := lo (small x y) (small x (swap y)) (small (swap x) y)

def high (x y : ℕ) :=
  hi (small x y) (small x (swap y)) (small (swap x) y) (small (swap x) (swap y))

theorem swap_mod (a : ℕ) (h : a < 2^64) : swap a % 2^32 = a / 2^32 := by
  unfold swap
  omega

theorem small_bound (a b : ℕ) : small a b ≤ (2^32-1)^2 := by
  rw [small,sq]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem expansion (x y : ℕ) (hx : x < 2^64) (hy : y < 2^64) :
    x*y = small x y + 2^32 * (small x (swap y) + small (swap x) y) +
      2^64 * small (swap x) (swap y) := by
  simp only [small,swap_mod x hx,swap_mod y hy]
  calc
    _ = (x%2^32 + 2^32*(x/2^32)) * (y%2^32 + 2^32*(y/2^32)) := by
      rw [Nat.mod_add_div,Nat.mod_add_div]
    _ = _ := by ring

theorem mask (x : ℕ) : x &&& 0xffffffff = x % 2^32 :=
  Nat.and_two_pow_sub_one_eq_mod x 32

theorem lo_eq (ll lh hl hh q : ℕ)
    (e : q = ll + 2^32 * (lh+hl) + 2^64 * hh) :
    lo ll lh hl = q % 2^64 := by
  simp only [lo,shl32,add64,Nat.shiftLeft_eq]
  omega

theorem hi_eq (ll lh hl hh q : ℕ)
    (e : q = ll + 2^32 * (lh+hl) + 2^64 * hh)
    (a : ll ≤ (2^32-1)^2) (b : lh ≤ (2^32-1)^2)
    (c : hl ≤ (2^32-1)^2) (d : hh ≤ (2^32-1)^2) :
    hi ll lh hl hh = q / 2^64 := by
  simp only [hi,mask,shr32,add64,Nat.shiftRight_eq_div_pow]
  omega

theorem exact_low (x y : ℕ) (hx : x < 2^64) (hy : y < 2^64) : low x y = x*y % 2^64 :=
  lo_eq _ _ _ _ _ (expansion x y hx hy)

theorem exact_high (x y : ℕ) (hx : x < 2^64) (hy : y < 2^64) : high x y = x*y / 2^64 :=
  hi_eq _ _ _ _ _ (expansion x y hx hy) (small_bound _ _) (small_bound _ _)
    (small_bound _ _) (small_bound _ _)

end Wide

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
