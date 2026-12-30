module
public import FormalProof4FHE.HasteBoots.HayateSwitchPackedOutput

@[expose] public section
/-! reduce192 is used on both integer diagonals before multiplying
the wrapped contribution by seven. The sixth coefficient requires
only the direct reduction. A horizontal sum combines the lanes. -/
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
namespace Output

def collapse (s : Buffer) (k : Fin 6) : Reg :=
  if k.val < 5 then
    canon ∘ zip addition (reduced (s.u k))
      (zip times (reduced (s.top k)) (dup (word 7)))
  else reduced (s.u k)

def result (s : Buffer) : Sextic := fun k => horizontal (collapse s k)

variable {s : Buffer} {n : ℕ} {v : Lane → K}

attribute [local irreducible] reduced canon addition times

theorem collapse_value (h : Represents s n v) (cap : n ≤ 2^20) (k : Fin 6) (i : Lane) :
    goldValue (collapse s k i) = basis.equivFun (v i) k := by
  obtain ⟨hu,hw⟩ := h.bounded cap k i
  rw [← (h k i).2,combined,collapse]
  split
  · have seven : goldValue (word 7) = 7 := by
      change ((7 : ℕ) : Goldilocks) = 7
      norm_num
    rw [Function.comp_apply,canon_value,zip,addition_eq,NativeGoldArithmetic.add_value,
      zip,times_value,dup,seven,reduced_value i (by omega),reduced_value i (by omega),
      Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  next ge =>
    have z : amount (get (s.top k) i) = 0 := by
      rw [Buffer.top,dite_eq_right ge]
      rfl
    rw [z,Nat.zero_mul,Nat.add_zero,reduced_value i (by omega)]

theorem result_value (h : Represents s n v) (cap : n ≤ 2^20) :
    value (result s) = ∑ i, v i := by
  apply basis.equivFun.injective
  rw [value,LinearEquiv.apply_symm_apply,map_sum]
  funext k
  change goldValue (horizontal (collapse s k)) = _
  rw [horizontal_value,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => collapse_value h cap k i)

end Output

end Packed

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
