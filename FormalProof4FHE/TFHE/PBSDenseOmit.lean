module
public import FormalProof4FHE.TFHE.PBSDenseFlat
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Dense
open Triple.Dormant Energy Tilt Circuit
variable (p : Trial)
set_option exponentiation.threshold 2096
theorem next_fresh (j i : RoundIdx) (old : Stored) (h : Live p.addr i old) :
    (𝔼 W, flag (p.omittedAt (i.val+1) j (p.step i old W))) ≤ 1/2^1024 := by
  by_cases hr : angle p.addr j % 2048 = 0
  · have hz (u : Stored) : ¬ p.omittedAt (i.val+1) j u := fun h' => h'.2.1 hr
    simp only [flag_false (hz _), Fintype.expect_const]
    norm_num
  refine le_trans ?_ (flat (advance_spreads p.t p.s p.x p.addr i j old h hr))
  apply Finset.expect_le_expect
  intro W _
  by_cases hu : p.omittedAt (i.val+1) j (p.step i old W)
  · rw [flag_true hu]
    exact (flag_true (no_fine hu.1)).ge
  · rw [flag_false hu]
    exact flag_nonneg _

theorem next_step (j i : RoundIdx) (R : RingTape) :
    (𝔼 W, flag (p.omittedAt (i.val+1) j (p.state (Function.update R i W) (i.val+1)))) ≤
    flag (p.omittedAt i.val j (p.state R i.val)) + 1/2^1024 := by
  simp only [Trial.state_resample]
  by_cases h : Live p.addr i (p.state R i.val)
  · exact le_add_of_nonneg_of_le (flag_nonneg _) (next_fresh p _ _ _ h)
  simp only [p.idle R i _ h, Fintype.expect_const, Trial.omittedAt, p.started_next i R, or_iff_left h]
  exact le_add_of_nonneg_right (by norm_num)

theorem next_bound (j : RoundIdx) (k : ℕ) (hk : k ≤ stock.n) :
    (𝔼 R, flag (p.omittedAt k j (p.state R k))) ≤ k * (1/2^1024) := by
  induction k with
  | zero =>
    have h (u) : ¬ p.omittedAt 0 j u := fun ⟨_,_,_,h,_⟩ => Nat.not_lt_zero _ h
    simp only [flag_false (h _), Fintype.expect_const, Nat.cast_zero, zero_mul, le_refl]
  | succ k ih =>
    let i : RoundIdx := ⟨k,hk⟩
    rw [refresh _ i]
    refine (Finset.expect_le_expect (fun R _ => next_step p j i R)).trans ?_
    rw [Finset.expect_add_distrib, Fintype.expect_const, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add_left (ih (Nat.le_of_succ_le hk)) _

theorem rare :
    (𝔼 R, flag (∃ j, p.omitted j (p.state R j.val))) ≤ 1/2^1005 := by
  have h (j : RoundIdx) : (𝔼 R, flag (p.omitted j (p.state R j.val))) ≤ stock.n * (1/2^1024:ℝ) :=
    (next_bound p j _ j.isLt.le).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast j.isLt.le) (by norm_num))
  refine (Circuit.Four.sum_bound _ h).trans ?_
  rw [Fintype.card_fin]
  norm_num [stock,tfhepp]


end Dense
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
