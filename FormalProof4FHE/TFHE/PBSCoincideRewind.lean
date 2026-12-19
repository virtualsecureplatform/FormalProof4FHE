module
public import FormalProof4FHE.TFHE.PBSCoincideBox
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Coincide
open Triple.Dormant Double Fiber
set_option exponentiation.threshold 18000

variable (p q : Trial)
def arrives (i : RoundIdx) (R : RingTape) :=
  ¬ equalDigits p q i (p.state R i.val) (q.state R i.val) ∧ box (diffMask p q R (i.val+1))

theorem arrives_bound : (𝔼 R, flag (∃ i, arrives p q i R)) ≤ 1/2^8182 := by
  apply rare
  intro i T
  simp only [arrives,diffMask,Trial.state_resample,Trial.state_update _ _ _ _ le_rfl]
  by_cases h : equalDigits p q i (p.state T i.val) (q.state T i.val)
  · simp only [h,not_true_eq_false,false_and,flag_false not_false,Fintype.expect_const]
    norm_num
  simp only [h,not_false_eq_true,true_and]
  exact volume (difference_spread p q i _ _ h)

/-- Locate the last differing gadget decomposition. All subsequent
computed CMUX additions cancel, including their finite FFT errors. -/
theorem backwards (hc : Common p q) (R : RingTape) (hn : ¬∃ i, arrives p q i R)
    (n : ℕ) (hu : n ≤ stock.n) (hb : box (diffMask p q R n)) :
    identical p q R n := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    let i : RoundIdx := ⟨n,hu⟩
    have hd : equalDigits p q i (p.state R i.val) (q.state R i.val) := by
      by_contra h
      exact hn ⟨i,h,hb⟩
    have prev : box (diffMask p q R n) := by
      intro j
      refine (hb j).of_eq (Int.ModEq.mul_left _ (Int.ModEq.symm ?_)) le_rfl
      unfold diffMask
      rw [p.state_step R i,q.state_step R i]
      exact exact_difference p q hc i _ _ hd _ _ _
    intro k hlt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h|h
    · exact ih (by omega) prev k h
    · exact (show k = i from Fin.ext h).symm ▸ hd

variable (s : Setup stock) (t : Twiddles) (r : RowWords)
  (i j : Fin 2048) (v : Vector)

theorem volume_mean :
    (𝔼 u, 𝔼 R, flag (box (diffMask (refTrial s t r u i) (refTrial s t r v j) R stock.n))) ≤
      1/2^6930 + 1/2^8168 := by
  have he := add_le_add (identical_mean s t r i j v)
    (Finset.expect_le Finset.univ_nonempty fun u _ =>
      arrives_bound (refTrial s t r u i) (refTrial s t r v j))
  simp only [← Finset.expect_add_distrib] at he
  refine le_trans ?_ (he.trans (by norm_num))
  refine Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun R _ => ?_
  exact flag_union fun h => or_iff_not_imp_right.mpr fun hn =>
    backwards _ _ (common_ref _ _ _ _ _ _ _) R hn _ le_rfl h
end Circuit.Coincide
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
