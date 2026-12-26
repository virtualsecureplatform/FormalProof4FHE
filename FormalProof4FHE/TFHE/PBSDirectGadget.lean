module
public import FormalProof4FHE.TFHE.PBSDirectTrace
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators
noncomputable section
variable (s : Setup stock) (t : Twiddles) (r : RowWords)

/-- All trials for a given switched mask and initial cell have the
same gadget data. The representative is chosen before averaging over R. -/
def possible (v : Vector) (k : Fin 2048) (R : RingTape) :=
  ∃ p, Represents s t r v p ∧ FitsKey joint p.s ∧ cell p = k ∧ issue p R

theorem possible_bound (v : Vector) (k : Fin 2048) :
    (𝔼 R, flag (possible s t r v k R)) ≤ 5/2^54 := by
  by_cases h : ∃ R, possible s t r v k R
  · obtain ⟨_,p,hp,hk,hc,_⟩ := h
    refine le_trans ?_ (issue_bound p hk)
    apply Finset.expect_le_expect
    intro R _
    by_cases he : possible s t r v k R
    · obtain ⟨q,hq,_,hj,hb⟩ := he
      rw [flag_true ((issue_eq s t r hp hq (hc.trans hj.symm) R).mpr hb)]
      unfold flag
      split <;> norm_num
    · rw [flag_false he]
      exact flag_nonneg _
  · simp only [flag_false (not_exists.mp h _),Fintype.expect_const]
    norm_num

def someCell (v : Vector) (R : RingTape) := ∃ k, possible s t r v k R

theorem cells_bound (v : Vector) :
    (𝔼 R, flag (someCell s t r v R)) ≤ 5/2^43 := by
  refine le_trans (b := 𝔼 R, ∑ k, flag (possible s t r v k R)) ?_ ?_
  · apply Finset.expect_le_expect
    intro R _
    by_cases he : someCell s t r v R
    · rw [flag_true he]
      obtain ⟨i,hi⟩ := he
      exact (flag_true hi).symm.le.trans (Finset.single_le_sum
        (f := fun k => flag (possible s t r v k R)) (fun _ _ => flag_nonneg _) (Finset.mem_univ i))
    · rw [flag_false he]
      exact Finset.sum_nonneg fun _ _ => flag_nonneg _
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum (fun k _ => possible_bound s t r v k)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

variable (a b : Tree)

def current (R : RingTape) (W : SwitchMasks) :=
  trial (withRing s R) t r (query (withRing s R) t r a b W) W

theorem realized (R : RingTape) (W : SwitchMasks) :
    Represents s t r (observed (withRing s R) t r a b W) (current s t r a b R W) :=
  ⟨rfl,exact_mask (withRing s R) t r _ W,rfl,rfl,trialStep (withRing s R) t r _ W⟩

def gap (R : RingTape) (W : SwitchMasks) :=
  ¬ Free (record (withRing s R) t r a b W)

/-- Only the two original mask tables are averaged. Every primitive
error word can be fixed in advance. -/
theorem gadget (hk : FitsKey joint s) :
    (𝔼 R, 𝔼 W, flag (¬ gap s t r a b R W ∧ issue (current s t r a b R W) R)) ≤ 5/2^43 := by
  refine le_trans (b := 𝔼 R, 𝔼 v, flag (someCell s t r v R)) ?_ ?_
  · apply Finset.expect_le_expect
    intro R _
    refine le_trans ?_ (dominate (withRing s R) t r a b
      (fun v => flag (someCell s t r v R)) (fun _ => flag_nonneg _))
    apply Finset.expect_le_expect
    intro W _
    by_cases h : ¬ gap s t r a b R W ∧ issue (current s t r a b R W) R
    · have hp : someCell s t r (observed (withRing s R) t r a b W) R :=
        ⟨_,_,realized s t r a b R W,⟨hk.low,hk.high⟩,rfl,h.2⟩
      rw [flag_true h,flag_true hp,flag_true (not_not.mp h.1),one_mul]
    · rw [flag_false h]
      exact mul_nonneg (flag_nonneg _) (flag_nonneg _)
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty (fun v _ => cells_bound s t r v)

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
