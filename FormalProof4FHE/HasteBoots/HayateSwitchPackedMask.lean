module
public import FormalProof4FHE.HasteBoots.HayateSwitchPackedMachine

@[expose] public section
/-! The bit mask drops the low three bits on the checked 64-bit
target. Prove that every tile has an integral number of full loads
and that neither addition of the tile size nor the lane step wraps. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Packed
open NativeFields NativeFieldRepresentation
open HayateGoldSix HayateGoldSix.Simd

open Wire (Sextic value)
namespace Tile
open Source.Code (Entry Path Total)

namespace Task
variable (t : Task)

theorem main_le : t.main ≤ t.limit := Nat.and_le_left

theorem main_mod : t.main % 8 = 0 := by
  change (t.limit &&& 18446744073709551608) % 2^3 = 0
  rw [Nat.and_mod_two_pow]
  exact Nat.and_zero _

theorem main_eq (fit : t.limit ≤ 2^63) : t.main = t.limit / 8 * 8 := by
  have div : t.main / 2^3 = t.limit / 2^3 := by
    rw [main,Nat.and_div_two_pow]
    apply Nat.and_two_pow_sub_one_of_lt_two_pow (n := 61)
    omega
  have h := t.main_mod
  omega

theorem remainder (fit : t.limit ≤ 2^63) : t.limit - t.main = t.limit % 8 := by
  rw [t.main_eq fit]
  omega

theorem begins {i : ℕ} (lt : i < t.main) (aligned : i % 8 = 0) :
    i < t.next i ∧ t.next i ≤ t.main ∧ t.next i - i ≤ 2^20 ∧ (t.next i - i) % 8 = 0 := by
  have h := t.main_mod
  unfold next
  omega

theorem beginTile (i : ℕ) (a : Sextic) (lt : i < t.main) (fit : t.limit ≤ 2^63) :
    Path vm body (t.outer i a) 4 (t.inner (t.next i) i a empty) := by
  intro b
  let e := t.outer i a
  let m := e.before vm body b 0
  have h : vm.run body (e.start b) 1 =
      .atBlock (if decide (i < t.main) then 18 else 19) m := rfl
  rw [decide_eq_true lt] at h
  rw [show 4 = 1+3 from rfl,Machine.run_add,h]
  refine ⟨rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  change Cell.word (min ((i+2^20)%2^64) t.main) = Cell.word (t.next i)
  have le := t.main_le
  rw [Nat.mod_eq_of_lt (by omega)]
  rfl

end Task

end Tile

end Packed

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
