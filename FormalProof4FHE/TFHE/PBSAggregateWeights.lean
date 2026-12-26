module
public import FormalProof4FHE.TFHE.PBSAggregateRenew
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Aggregate
open Triple.Dormant Energy

open Circuit

/-- Kernel-checkable integer tests for the two correlated weight limits.
The mask secret is part of the high secret. -/
def checkWeight (l : Limits) (k : ℕ) :=
  Exact.tail 0 (630-l.low) * 2^(k+1) ≤ 2^630 ∧
  Exact.tail 394 (1024-l.high) * 2^(k+1) ≤ 2^630*3^394

set_option exponentiation.threshold 1200
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000 in
theorem weight_checks : checkWeight typical.limits 4 ∧ checkWeight middle.limits 10 ∧
    checkWeight upper.limits 20 := by
  unfold checkWeight
  decide +kernel

def exceedsLimit (l : Limits) (s : Secret) := ¬ FitsKey l (secret s)

theorem low_count (l : Limits) (k : ℕ) (h : checkWeight l k) :
    (𝔼 x : BinaryKey, flag (l.low < lowWeight x)) ≤ 1/2^(k+1) := by
  have he (x : BinaryKey) : l.low < lowWeight x ↔ Exact.bz x < 630 - l.low := by
    have := Exact.bc x
    omega
  simp_rw [he]
  rw [Exact.probability _ _ _ Exact.binary]
  have hc : Fintype.card BinaryKey = 2^630 := by simp [BinaryKey,stock,tfhepp]
  rw [hc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast h.1

theorem high_count (l : Limits) (k : ℕ) (h : checkWeight l k) :
    (𝔼 s : Secret, flag (l.high < highWeight (secret s))) ≤ 1/2^(k+1) := by
  have he (s : Secret) : l.high < highWeight (secret s) ↔
      Exact.bz s.1 + Exact.tz s.2 < 1024 - l.high := by
    rw [high_split]
    change l.high < lowWeight s.1 + ternaryWeight s.2 ↔ _
    have := Exact.bc s.1
    have := Exact.tc s.2
    omega
  simp_rw [he]
  rw [Exact.probability (fun s : Secret => Exact.bz s.1 + Exact.tz s.2) 394 _ Exact.joint]
  have hc : Fintype.card Secret = 2^630*3^394 := by
    simp [Secret,Suffix,stock,tfhepp,switched,copied]
  rw [hc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast h.2

theorem weight_tail (l : Limits) (k : ℕ) (h : checkWeight l k) :
    (uniform Secret).real (Set.ofPred (exceedsLimit l)) ≤ 1/2^k := by
  rw [uniform_mean]
  have hl : (𝔼 s : Secret, flag (l.low < lowWeight s.1)) ≤ 1/2^(k+1) := by
    rw [← Finset.univ_product_univ, Finset.expect_product]
    simpa only [Fintype.expect_const] using low_count l k h
  have hh := add_le_add hl (high_count l k h)
  rw [← Finset.expect_add_distrib] at hh
  refine le_trans ?_ (hh.trans ?_)
  · apply Finset.expect_le_expect
    intro s _
    apply flag_union
    intro hx
    by_contra! hn
    exact hx ⟨hn.1,hn.2⟩
  rw [pow_succ]
  exact le_of_eq (by ring)

end Aggregate
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
