module
public import FormalProof4FHE.HasteBoots.NativeGoldArithmetic

@[expose] public section
/-! The split u128 / u64 accumulators in goldilocks/extension.rs.
The upper lane needs 31 bits at reduction. Both inputs to a product
can use any 64-bit Goldilocks representative. -/
namespace FormalProof4FHE.HasteBoots.HayateGoldSix.Lazy

open NativeFields NativeFieldRepresentation NativeGoldArithmetic
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000



abbrev Acc := ℕ × ℕ

/-- Interpret the two machine limbs as an integer before reduction. -/
def Holds (x : Acc) (n : ℕ) : Prop :=
  x.1 < 2^128 ∧ x.2 < 2^64 ∧ x.1 + 2^128 * x.2 = n

theorem init (p : ℕ) (hp : p < 2^128) : Holds (p,0) p :=
  ⟨hp,by exact (by decide : 0 < 2^64),by simp⟩

theorem zero : Holds (0,0) 0 := init _ (by decide)

def plus (x : Acc) (p : ℕ) : Acc :=
  ((x.1+p) % 2^128, (x.2 + if 2^128 ≤ x.1+p then 1 else 0) % 2^64)

def merge (x y : Acc) : Acc :=
  ((x.1+y.1) % 2^128, ((x.2+y.2) % 2^64 + if 2^128 ≤ x.1+y.1 then 1 else 0) % 2^64)

def seven (x : Acc) : Acc :=
  let t₀ := (x.1 % 2^64 * 7) % 2^128
  let t₁ := (((x.1 >>> 64) * 7) % 2^128 + (t₀ >>> 64)) % 2^128
  (t₀ % 2^64 ||| (((t₁ % 2^64) <<< 64) % 2^128),
   ((x.2 * 7) % 2^64 + ((t₁ >>> 64) % 2^64)) % 2^64)

def finish (x : Acc) : GoldWord :=
  sub (reduce ⟨x.1 % 2^128, Nat.mod_lt _ (by decide)⟩)
    ⟨(x.2 <<< 32) % 2^64, Nat.mod_lt _ (by decide)⟩

variable {x y : Acc} {m n p : ℕ}

theorem Holds.merge (hx : Holds x m) (hy : Holds y n)
    (h : m + n < 2^192) : Holds (merge x y) (m + n) := by
  unfold Holds at *
  unfold Lazy.merge
  dsimp only
  norm_num only [Nat.reducePow] at *
  split_ifs <;> omega

theorem Holds.plus (hx : Holds x m) (hp : p < 2^128)
    (h : m + p < 2^192) : Holds (plus x p) (m + p) := by
  have hy := hx.merge (init p hp) h
  simpa only [Lazy.merge, Nat.add_zero, Nat.mod_eq_of_lt hx.2.1, Lazy.plus] using hy

theorem join_halves (a b : ℕ) :
    a % 2^64 ||| (((b % 2^64) <<< 64) % 2^128) =
      a % 2^64 + b % 2^64 * 2^64 := by
  have small : (b % 2^64) <<< 64 < 2^128 := by
    rw [Nat.shiftLeft_eq]
    norm_num only [Nat.reducePow]
    omega
  rw [Nat.mod_eq_of_lt small, Nat.or_comm,
    ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt a (by decide : 0 < 2^64)),
    Nat.shiftLeft_eq, Nat.add_comm]

theorem Holds.seven (hx : Holds x m) (h : m * 7 < 2^192) :
    Holds (seven x) (m * 7) := by
  unfold Holds at *
  unfold Lazy.seven
  dsimp only
  rw [join_halves]
  simp only [Nat.shiftRight_eq_div_pow, Nat.reducePow] at *
  have l : x.1 % 2^64 * 7 < 2^128 := by norm_num only [Nat.reducePow]; omega
  have u : x.1 / 2^64 * 7 < 2^128 := by norm_num only [Nat.reducePow]; omega
  have t : x.1 / 2^64 * 7 + x.1 % 2^64 * 7 / 2^64 < 2^128 := by
    norm_num only [Nat.reducePow]; omega
  have hi : x.2 * 7 < 2^64 := by norm_num only [Nat.reducePow]; omega
  norm_num only [Nat.reducePow] at l u t hi
  rw [Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt u,Nat.mod_eq_of_lt t,Nat.mod_eq_of_lt hi]
  have td : (x.1 / 2^64 * 7 + x.1 % 2^64 * 7 / 2^64) / 2^64 < 2^64 := by
    norm_num only [Nat.reducePow]; omega
  norm_num only [Nat.reducePow] at td
  rw [Nat.mod_eq_of_lt td]
  omega

theorem Holds.safe (hx : Holds x m) (h : m < 2^159) :
    x.2 < 2^31 ∧ x.2 <<< 32 < 2^64 := by
  unfold Holds at hx
  rw [Nat.shiftLeft_eq]
  norm_num only [Nat.reducePow] at *
  omega

theorem Holds.finish (hx : Holds x m) (h : m < 2^159) :
    goldValue (finish x) = (m : Goldilocks) := by
  have eq : ((2^128 : ℕ) : Goldilocks) = -((2^32 : ℕ) : Goldilocks) := by decide +kernel
  rw [Lazy.finish,sub_value,reduce_value,goldValue]
  dsimp only
  rw [Nat.mod_eq_of_lt hx.1,Nat.mod_eq_of_lt (hx.safe h).2,Nat.shiftLeft_eq,
    ← hx.2.2,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,eq]
  ring

theorem prod_lt (a b : GoldWord) : a.val * b.val < 2^128 :=
  (mulWide a b).isLt


end
end FormalProof4FHE.HasteBoots.HayateGoldSix.Lazy
