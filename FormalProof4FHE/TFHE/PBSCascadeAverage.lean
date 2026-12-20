module
public import FormalProof4FHE.TFHE.PBSCascadeWeight
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Cascade
open Double Triple.Dormant Fiber Priority
variable (a k : ℕ) (s : Setup stock) (t : Twiddles) (input : ℕ → Cipher) (r : RowWords)
    (R : RingTape)
local notation "C" => fun W => prior s t input (R,W,r)

variable {l : ℕ} {v : ℚ}
variable (hc : admissible a l v) (os : List Op) (hm : l ≤ os.length) (hl : route a os)

include hc hm hl in
/-- A backward summation by height. The probability of low height
increases by at most the factor 4/3 in the bound while each extra
pivot reduces the new comparison volume by the factor 2/3. -/
theorem average (hk : k ≤ 2586) :
    (𝔼 R, 𝔼 W, factor k s t input os (R,W,r)) ≤ 3*v*expense (Priority.width k) := by
  obtain ⟨_,_,hv,_⟩ := of_decide_eq_true hc
  have hv' : (1:ℝ) ≤ v := by exact_mod_cast hv
  suffices ∀ j, k+j = 2586 →
      (𝔼 R, 𝔼 W, factor k s t input os (R,W,r)) ≤ 3*v*expense (Priority.width k) from
    this (2586-k) (by omega)
  intro j hj
  induction j generalizing k with
  | zero =>
    rw [Nat.add_zero] at hj
    subst k
    have he : (1:ℝ) ≤ 3*v*expense (Priority.width 2586) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hv') start
    refine (Finset.expect_le Finset.univ_nonempty fun R _ =>
      Finset.expect_le Finset.univ_nonempty fun W _ => ?_).trans he
    rw [factor,shrink,Nat.sub_eq_zero_of_le (min_le_right _ _),pow_zero,mul_one,flag]
    split <;> norm_num
  | succ j ih =>
    have hn : k < 2586 := by omega
    have ht := ih (k+1) (by omega) (by omega)
    have he := probability a k s t input r hc hk os hm hl
    simp only [step k s t input hn,Finset.expect_add_distrib,← Finset.mul_expect]
    rw [increase k hn] at ht
    exact (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 1/3))
      (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2/3))).trans_eq (by ring)
end Circuit.Cascade
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
