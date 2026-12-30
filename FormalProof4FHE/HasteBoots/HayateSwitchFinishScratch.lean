module
public import FormalProof4FHE.HasteBoots.HayateSwitchFinishScale

@[expose] public section
/-! A tensor expansion overwrites the entire scratch vector, independently of its previous contents. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Finish
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
variable (u : Tensor n K) (old : Fn) (j i : ℕ)

def product (t : ℕ) := u.scale * ∏ l ∈ range j, fac u l (t.testBit l)

theorem product_value : product u n = u.value := by
  funext i
  rw [product,← Fin.prod_univ_eq_prod_range,Tensor.value]
  congr 1
  refine prod_congr rfl fun l _ => ?_
  rw [fac,Shrink.storeTerm]
  dsimp only
  rw [dite_eq_left l.isLt]

theorem low_product (h : i < 2^j) :
    product u (j+1) i = product u j i * fac u j false := by
  rw [product,prod_range_succ,Nat.testBit_eq_false_of_lt h,← mul_assoc]
  rfl

theorem high_product (h : i < 2^j) :
    product u (j+1) (i+2^j) = product u j i * fac u j true := by
  rw [product,prod_range_succ,Nat.add_comm i,Nat.testBit_two_pow_add_eq,
    Nat.testBit_eq_false_of_lt h,← mul_assoc,product]
  congr 2
  refine prod_congr rfl fun l hl => ?_
  have eq := Nat.testBit_mod_two_pow (i+2^j) j l
  rw [Nat.add_mod_right,Nat.mod_eq_of_lt h,decide_eq_true (mem_range.mp hl),Bool.true_and] at eq
  rw [Nat.add_comm,← eq]

def buf (t : ℕ) :=
  if t < i ∨ (2^j ≤ t ∧ t < 2^j+i) then product u (j+1) t
  else if t < 2^j then product u j t else old t

def high (t : ℕ) :=
  if t = i+2^j then product u (j+1) t else buf u old j i t

theorem seed (pos : 0 < d) :
    (arr d old).replace [0] (ext u.scale) = arr d (buf u old 0 0) := by
  refine store_eq pos _ ?_ fun t _ ne => ?_
  · simp [buf,product]
  · simp [buf,show ¬t < 1 by omega]

theorem previous (h : i < 2^j) : buf u old j i i = product u j i := by
  simp [buf,h,Nat.not_le.mpr h]

theorem insert_high (h : i < 2^j) (room : i+2^j < d) :
    (arr d (buf u old j i)).replace [i+2^j] (ext (product u j i * fac u j true)) =
      arr d (high u old j i) := by
  refine store_eq room _ ?_ fun t _ ne => ?_
  · simp only [high,ite_true,high_product u j i h]
  · exact ite_eq_right ne

theorem insert_low (h : i < 2^j) (room : i+2^j < d)
    (m : Mem) (dst : m.slots 15 = arr d (high u old j i)) :
    update m 15 i (· * fac u j false) = some (.empty,m.write 15 (arr d (buf u old j (i+1)))) := by
  refine update_eq m dst (by omega) _ ?_ fun t _ ne => ?_
  · rw [high,ite_eq_right (show i ≠ i+2^j by omega),previous _ _ _ _ h,← low_product _ _ _ h]
    exact ite_eq_left (Or.inl (Nat.lt_succ_self i))
  · by_cases hi : t = i+2^j
    · rw [high,ite_eq_left hi]
      exact ite_eq_left (Or.inr (by omega))
    · rw [high,ite_eq_right hi,buf,buf]
      simp only [show (t < i+1 ∨ 2^j ≤ t ∧ t < 2^j+(i+1)) ↔
               (t < i ∨ 2^j ≤ t ∧ t < 2^j+i) by omega]

theorem next_buf : buf u old j (2^j) = buf u old (j+1) 0 := by
  funext t
  rw [buf,buf,ite_eq_right (show ¬(t < 0 ∨ 2^(j+1) ≤ t ∧ t < 2^(j+1)+0) by omega),pow_succ]
  by_cases h : t < 2^j*2
  · rw [ite_eq_left (by omega),ite_eq_left h]
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right h]

theorem scratch : arr (2^n) (buf u old n 0) = arr (2^n) u.value := by
  refine arr_congr fun t lt => ?_
  simp [buf,lt,product_value]

end Finish

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
