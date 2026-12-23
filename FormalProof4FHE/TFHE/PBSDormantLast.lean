module
public import FormalProof4FHE.TFHE.PBSDormantCancel
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section

namespace Triple
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096
namespace Dormant

theorem monoFlag {a b : Prop} (h : a → b) : flag a ≤ flag b := by
  by_cases ha : a
  · rw [flag_true ha,flag_true (h ha)]
  rw [flag_false ha]
  exact flag_nonneg _

theorem once (f : RoundIdx → RingTape → Prop)
    (h : ∀ i R, (𝔼 W, flag (f i (Function.update R i W))) ≤ 1/2^80) :
    (𝔼 R, flag (∃ i, f i R)) ≤ 1/2^70 := by
  refine le_trans (b := 𝔼 R, ∑ i, flag (f i R)) ?_ ?_
  · apply Finset.expect_le_expect
    intro R _
    by_cases he : ∃ i, f i R
    · rw [flag_true he]
      obtain ⟨i,hi⟩ := he
      exact (flag_true hi).symm.le.trans (Finset.single_le_sum
        (f := fun j => flag (f j R)) (fun _ _ => flag_nonneg _) (Finset.mem_univ i))
    · rw [flag_false he]
      exact Finset.sum_nonneg fun _ _ => flag_nonneg _
  have hh (i : RoundIdx) : (𝔼 R, flag (f i R)) ≤ 1/2^80 := by
    rw [refresh _ i]
    exact Finset.expect_le Finset.univ_nonempty (fun R _ => h i R)
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum (fun i _ => hh i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,show stock.n = 630 by rfl,nsmul_eq_mul]
  norm_num

variable (p q : Trial) (R : RingTape)

def hit (i : RoundIdx) (T : RingTape) :=
  ¬ cancel p q i (p.state T i.val) (q.state T i.val) ∧
    box 200000 (totalMask p q T (i.val+1))

theorem hit_bound : (𝔼 T, flag (∃ i, hit p q i T)) ≤ 1/2^70 := by
  apply once
  intro i T
  simp only [hit,totalMask,Trial.state_resample,Trial.state_update _ _ _ _ le_rfl]
  by_cases h : cancel p q i (p.state T i.val) (q.state T i.val)
  · simp only [h,not_true_eq_false,false_and,flag_false not_false,Fintype.expect_const]
    norm_num
  simp only [h,not_false_eq_true,true_and]
  exact box_bound (spread_pair p q i _ _ h) le_rfl

theorem rewind (hk : p.addr.key = q.addr.key) (hn : ¬ ∃ i, hit p q i R)
    (n : ℕ) (hu : n ≤ stock.n)
    (hb : box (160000 - 34*n) (totalMask p q R n)) : allCancel p q R n := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    let i : RoundIdx := ⟨n,hu⟩
    have hc : cancel p q i (p.state R i.val) (q.state R i.val) := by
      by_contra h
      exact hn ⟨i,h,fun j => (hb j).of_eq (Int.ModEq.refl _) (by omega)⟩
    have prev : box (160000 - 34*n) (totalMask p q R n) := by
      intro j
      have he : small 34 (totalMask p q R (n+1) (coord j) - totalMask p q R n (coord j)) := by
        unfold totalMask
        rw [p.state_step R i,q.state_step R i]
        exact cancel_step p q i _ _ hk hc _ _
      have h := (hb j).add he.neg
      rw [← sub_eq_add_neg,sub_sub_cancel] at h
      exact h.of_eq (Int.ModEq.refl _) (by omega)
    intro k hlt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h|h
    · exact ih (by omega) prev k h
    · exact (show k = i from Fin.ext h).symm ▸ hc

end Dormant
end Triple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
