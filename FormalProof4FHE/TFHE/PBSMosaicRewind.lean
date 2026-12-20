module
public import FormalProof4FHE.TFHE.PBSMosaicIdentify
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mosaic
open Double Triple.Dormant Fiber
set_option exponentiation.threshold 20000

variable (p q : Trial) (z : Index → ℤ)
def arrives (i : RoundIdx) (R : RingTape) :=
  ¬ equalDigits p q i (p.state R i.val) (q.state R i.val) ∧ region z (diffMask p q R (i.val+1))

theorem arrives_bound : (𝔼 R, flag (∃ i, arrives p q z i R)) ≤ 1/2^6946 := by
  refine (Four.sum_bound _ (b := 1/2^6956) ?_).trans ?_
  · intro i
    rw [refresh _ i]
    refine Finset.expect_le Finset.univ_nonempty fun T _ => ?_
    simp only [arrives,diffMask,Trial.state_resample,Trial.state_update _ _ _ _ le_rfl]
    by_cases h : equalDigits p q i (p.state T i.val) (q.state T i.val)
    · simp only [h,not_true_eq_false,false_and,flag_false not_false,Fintype.expect_const]
      norm_num
    simp only [h,not_false_eq_true,true_and]
    exact volume (difference_spread p q i _ _ h) _
  rw [Fintype.card_fin,show stock.n = 630 by rfl]
  norm_num

/-- Locate the last differing gadget decomposition. All subsequent
computed CMUX additions cancel, including their finite FFT errors. -/
theorem backwards (hc : Common p q) (R : RingTape) (hn : ¬∃ i, arrives p q z i R)
    (n : ℕ) (hu : n ≤ stock.n) (hb : region z (diffMask p q R n)) :
    identical p q R n := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    let i : RoundIdx := ⟨n,hu⟩
    have hd : equalDigits p q i (p.state R i.val) (q.state R i.val) := by
      by_contra h
      exact hn ⟨i,h,hb⟩
    have prev : region z (diffMask p q R n) := by
      intro j
      refine (hb j).of_eq ((Int.ModEq.mul_left _ (Int.ModEq.symm ?_)).add_right _) le_rfl
      unfold diffMask
      rw [p.state_step R i,q.state_step R i]
      exact exact_difference p q hc i _ _ hd _ _ _
    intro k hlt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h|h
    · exact ih (by omega) prev k h
    · exact (show k = i from Fin.ext h).symm ▸ hd
end Circuit.Mosaic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
