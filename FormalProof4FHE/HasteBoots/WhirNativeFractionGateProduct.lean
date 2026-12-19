module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionGateExact

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionGateProduct
open WhirGateLayout (Expr Gate)
open WhirOtp (block scaled)
open WhirMultiProof (extValue)
open WhirGoldFour (K basis)
noncomputable section

open WhirNativeFractionGateShape (Addresses top inner addresses operand pair entry)
open WhirGateLayout (affine)
open WhirOtp (Memory pad eval_scaled eval_block)

def eval (m : Memory) (x : Gate) := affine m x.a * affine m x.b + pad m x.offset

theorem product (m : Memory) (i : ℕ) (x : Addresses) (h : addresses i = some x) :
    eval m (entry i) = pad m x.a * pad m x.b + pad m x.out := by
  simp only [eval,entry,h,pair,affine,operand,eval_scaled,eval_block,zero_add,
    neg_one_mul,neg_mul_neg]

theorem copy (m : Memory) (i : ℕ) (h : addresses i = none) :
    eval m (entry i) = pad m (4*i) := by
  simp only [eval,entry,h,affine,WhirOtp.eval,List.map_nil,List.sum_nil,
    zero_add,mul_zero]

theorem bounded {i : ℕ} {x : Addresses} (h : addresses i = some x) :
    x.a + 4 ≤ 32768 ∧ x.b + 4 ≤ 32768 ∧ x.out + 4 ≤ 32768 := by
  unfold addresses at h
  split_ifs at h
  all_goals rw [← Option.some.inj h]
  all_goals simp only [top,WhirNativeFractionGateShape.inner]; split_ifs <;> omega

theorem active (i : ℕ) : (addresses i).isSome = decide (i < 1625) := by
  unfold addresses
  split_ifs <;> simp only [Option.isSome_some,Option.isSome_none] <;>
    first | exact (decide_eq_true (by omega)).symm | exact (decide_eq_false (by omega)).symm

theorem terms (i : ℕ) :
    (entry i).a.terms.length ≤ 4 ∧ (entry i).b.terms.length ≤ 4 := by
  unfold entry
  cases addresses i <;> simp [operand,pair,block,scaled]

theorem counted (n : ℕ) :
    ((List.range n).filter (fun i => decide (i < 1625))).length = min n 1625 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.filter_append,List.length_append,ih]
    by_cases h : n < 1625 <;> simp [h] <;> omega

theorem price :
    ((List.range 1745).filter (fun i => (addresses i).isSome)).length = 1625 := by
  simp only [active]
  exact counted 1745

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionGateProduct
