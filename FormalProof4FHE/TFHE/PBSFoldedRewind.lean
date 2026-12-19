module
public import FormalProof4FHE.TFHE.PBSFoldedBox
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Folded
open Double Triple.Dormant Fiber Smooth
set_option exponentiation.threshold 18000

variable (p q : Trial) (b : Bool) (z : Suffix → ℤ)

def incident (i : RoundIdx) (T : RingTape) :=
  ¬ equalDigits p q i (p.state T i.val) (q.state T i.val) ∧
    region b z (diffMask p q T (i.val+1))

theorem separated : (𝔼 T, flag (∃ i, incident p q b z i T)) ≤ 630*gridCost := by
  refine (Four.sum_bound (incident p q b z) (b := gridCost) ?_).trans (by rw [Fintype.card_fin,show stock.n = 630 by rfl,Nat.cast_ofNat])
  intro i
  rw [refresh _ i]
  apply Finset.expect_le Finset.univ_nonempty
  intro T _
  simp only [incident,diffMask,Trial.state_resample,Trial.state_update _ _ _ _ le_rfl]
  by_cases h : equalDigits p q i (p.state T i.val) (q.state T i.val)
  · simp only [h,not_true_eq_false,false_and,flag_false not_false,Fintype.expect_const]
    unfold gridCost
    positivity
  simp only [h,not_false_eq_true,true_and]
  exact box (difference_spread p q i _ _ h) b z


variable (R : RingTape) (hk : Common p q)
include hk
theorem rewind (hn : ¬ ∃ i, incident p q b z i R)
    (n : ℕ) (hu : n ≤ stock.n)
    (hb : region b z (diffMask p q R n)) : identical p q R n := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    let i : RoundIdx := ⟨n,hu⟩
    have hc : equalDigits p q i (p.state R i.val) (q.state R i.val) := by
      by_contra h
      exact hn ⟨i,h,hb⟩
    have prev : region b z (diffMask p q R n) := by
      intro j
      refine (hb j).congr (Int.ModEq.add_right _ (Int.ModEq.mul_left _ (Int.ModEq.symm ?_)))
      unfold diffMask
      rw [p.state_step R i,q.state_step R i]
      exact exact_difference p q hk i _ _ hc _ _ _
    intro k hlt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h|h
    · exact ih (by omega) prev k h
    · exact (show k = i from Fin.ext h).symm ▸ hc
end Circuit.Folded
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
