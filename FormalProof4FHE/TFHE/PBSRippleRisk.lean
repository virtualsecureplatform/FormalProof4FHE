module
public import FormalProof4FHE.TFHE.PBSRippleAverage
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Ripple
open Double Triple.Dormant Fiber Priority Cascade
variable (a k : ℕ) (s : Setup stock) (t : Twiddles)
    (input : RingTape → ℕ → Cipher) (r : RowWords)
variable {l : ℕ} (v : ℚ)

variable (os : List Op) (p o : Op)
local notation "N" => (p::os)
local notation "M" => (os.length+1)

theorem applied (hc : admissible a l v) (hk : k ≤ 2662)
    (hm : l ≤ M) (hl : route a N) (h : readsLast o) :
    (𝔼 R, 𝔼 W, flag (stops k s t (input R) N o (R,W,r))) ≤ Cascade.cost k v M := by
  have hb : (𝔼 R, (𝔼 W, Real.sqrt (Cascade.factor k s t (input R) N (R,W,r)))^2) ≤ 3*Cascade.reserve k v := by
    have hg := average a k s t input r hc N hm hl hk
    rw [Cascade.reserve,←mul_assoc]
    refine le_trans ?_ hg
    refine Finset.expect_le_expect fun R _ => le_trans (Smooth.square _) ?_
    simp only [Real.sq_sqrt (factor_nn _ _ _ _ _ _)]
    exact le_rfl
  refine (Finset.expect_le_expect (fun R _ => outer k s t (input R) r R os p o hk h)).trans ?_
  apply le_of_sq_le_sq _ (cost_nn _ _ _)
  obtain ⟨_,_,hv,_⟩ := of_decide_eq_true hc
  have hn := mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (reserve_nn k v (zero_le_one.trans hv))
  rw [Cascade.cost,mul_pow,Priority.toll_sq,multiplier,Real.sq_sqrt hn]
  exact (Smooth.cauchy _ _).trans (mul_le_mul hb (Priority.mean_rate _ _ _ _
    (by unfold spanSize;positivity)) (Finset.expect_nonneg fun _ _ => sq_nonneg _) hn)
end Circuit.Ripple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
