module
public import FormalProof4FHE.TFHE.PBSFourSparse
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Four
open Double
open Triple.Dormant

theorem sum_bound {ι : Type} [Fintype ι] {α : Type} [Fintype α]
    (P : ι → α → Prop) {b : ℝ} (h : ∀ i, (𝔼 a, flag (P i a)) ≤ b) :
    (𝔼 a, flag (∃ i, P i a)) ≤ Fintype.card ι * b := by
  refine (Finset.expect_le_expect (fun a _ => union_flags (fun i => P i a))).trans ?_
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

variable (p : Trial)
def sparseStep (i : RoundIdx) (R : RingTape) :=
  Live p.addr i (p.state R i.val) ∧ sparse (doubled (p.state R (i.val+1)))

theorem sparse_step_bound (i : RoundIdx) :
    (𝔼 R, flag (sparseStep p i R)) ≤ 1/2^68 := by
  rw [refresh _ i]
  apply Finset.expect_le Finset.univ_nonempty
  intro R _
  simp only [sparseStep,Trial.state_resample,Trial.state_update _ _ _ _ le_rfl]
  by_cases h : Live p.addr i (p.state R i.val)
  · simp only [h,true_and]
    exact sparse_bound (f := p.step i (p.state R i.val)) (step_spread p i _ h)
  simp only [h,false_and,flag_false not_false,Fintype.expect_const]
  norm_num

theorem sparse_last (R : RingTape) (n : ℕ) (hn : n ≤ stock.n) (hs : p.started n)
    (h : sparse (doubled (p.state R n))) : ∃ i, sparseStep p i R := by
  induction n with
  | zero => obtain ⟨i,hi,_⟩ := hs; omega
  | succ n ih =>
    let i : RoundIdx := ⟨n,hn⟩
    by_cases hl : Live p.addr i (p.state R i.val)
    · exact ⟨i,hl,h⟩
    rw [p.state_step R i,p.idle R i _ hl] at h
    exact ih (by omega) (((p.started_next i R).mp hs).resolve_right hl) h

variable (s : Setup stock) (t : Twiddles) (r : RowWords)
theorem sparse_cell (j : Fin 2048) :
    (𝔼 u, 𝔼 R, flag (sparse (Double.result s t r u j R))) ≤ 1/2^58 := by
  refine le_trans (b := 𝔼 u, (flag (still u) + 630/2^68)) ?_ ?_
  · apply Finset.expect_le_expect
    intro u _
    by_cases h : still u
    · rw [flag_true h]
      refine le_trans ?_ (le_add_of_nonneg_right (by norm_num))
      apply Finset.expect_le Finset.univ_nonempty
      intro R _
      unfold flag
      split <;> norm_num
    let P := refTrial s t r u j
    rw [flag_false h,zero_add]
    refine le_trans ?_ ((sum_bound (sparseStep P) (sparse_step_bound P)).trans ?_)
    · exact Finset.expect_le_expect fun R _ => monoFlag (sparse_last P R stock.n le_rfl
        (active_start s t r u j h))
    rw [Fintype.card_fin,show stock.n = 630 by rfl]
    norm_num
  rw [Finset.expect_add_distrib,Fintype.expect_const]
  exact (add_le_add_left still_bound _).trans (by norm_num)

def anySparse (u : Vector) (R : RingTape) :=
  ∃ j, sparse (Double.result s t r u j R)

theorem sparse_cells : (𝔼 u, 𝔼 R, flag (anySparse s t r u R)) ≤ 1/2^47 := by
  refine le_trans (b := 𝔼 u, 𝔼 R, ∑ j, flag (sparse (Double.result s t r u j R))) ?_ ?_
  · exact Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ => union_flags _
  simp only [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum (fun j _ => sparse_cell s t r j)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

def anyPair (u v : Vector) (R : RingTape) :=
  ∃ i j, sameBits (Double.result s t r u i R) (Double.result s t r v j R)

theorem pair_cells : (𝔼 v, 𝔼 u, 𝔼 R, flag (anyPair s t r u v R)) ≤ 1/2^46 := by
  let h := fun u v R i j => sameBits (Double.result s t r u i R) (Double.result s t r v j R)
  refine le_trans (b := 𝔼 v, 𝔼 u, 𝔼 R, ∑ i, ∑ j, flag (h u v R i j)) ?_ ?_
  · apply Finset.expect_le_expect
    intro v _
    apply Finset.expect_le_expect
    intro u _
    apply Finset.expect_le_expect
    intro R _
    exact (union_flags (fun i => ∃ j, h u v R i j)).trans
      (Finset.sum_le_sum fun _ _ => union_flags _)
  simp only [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
    Finset.expect_le Finset.univ_nonempty (fun v _ => common_bound s t r i j v)))).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

end Circuit.Four
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
