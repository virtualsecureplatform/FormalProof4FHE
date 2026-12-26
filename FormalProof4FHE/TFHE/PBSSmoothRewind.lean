module
public import FormalProof4FHE.TFHE.PBSSmoothCollision
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Smooth
open Double Triple.Dormant Fiber
set_option exponentiation.threshold 18000

variable (p q : Trial) (z : Suffix → ℤ)

def badStep (i : RoundIdx) (T : RingTape) :=
  ¬ equalDigits p q i (p.state T i.val) (q.state T i.val) ∧
    box z (diffMask p q T (i.val+1))

theorem separated_bound : (𝔼 T, flag (∃ i, badStep p q z i T)) ≤ 1/2^6904 := by
  apply Smooth.rare
  intro i T
  simp only [badStep,diffMask,Trial.state_resample,Trial.state_update _ _ _ _ le_rfl]
  by_cases h : equalDigits p q i (p.state T i.val) (q.state T i.val)
  · simp only [h,not_true_eq_false,false_and,flag_false not_false,Fintype.expect_const]
    norm_num
  simp only [h,not_false_eq_true,true_and]
  exact Smooth.box_bound (difference_spread p q i _ _ h) z


variable (R : RingTape) (hk : Common p q)
include hk
theorem rewind_gap (hn : ¬ ∃ i, badStep p q z i R)
    (n : ℕ) (hu : n ≤ stock.n)
    (hb : box z (diffMask p q R n)) : identical p q R n := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    let i : RoundIdx := ⟨n,hu⟩
    have hc : equalDigits p q i (p.state R i.val) (q.state R i.val) := by
      by_contra h
      exact hn ⟨i,h,hb⟩
    have prev : box z (diffMask p q R n) := by
      intro j
      refine (hb j).congr (Int.ModEq.add_right _ (Int.ModEq.symm ?_))
      unfold diffMask
      rw [p.state_step R i,q.state_step R i]
      exact exact_difference p q hk i _ _ hc _ _ _
    intro k hlt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h|h
    · exact ih (by omega) prev k h
    · exact (show k = i from Fin.ext h).symm ▸ hc


theorem fixed_bound (k : RoundIdx) (hs : p.started k.val) (hm : mismatch p q k) :
    (𝔼 T, flag (box z (diffMask p q T stock.n))) ≤ 1/2^6903 := by
  have hh := add_le_add (Smooth.separated_bound p q z) (Smooth.identical_bound p q hk.key k hs hm)
  rw [← Finset.expect_add_distrib] at hh
  refine le_trans ?_ (hh.trans (by norm_num))
  apply Finset.expect_le_expect
  intro T _
  apply flag_union
  intro ha
  apply or_iff_not_imp_left.mpr
  intro hn
  exact Smooth.rewind_gap p q z T hk hn stock.n le_rfl ha
end Circuit.Smooth
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
