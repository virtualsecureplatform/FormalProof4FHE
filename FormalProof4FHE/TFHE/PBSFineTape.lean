module
public import FormalProof4FHE.TFHE.PBSFineRow
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Fine
open Triple.Dormant Energy

/- An exponential moment test after a live operation. Idle steps
can reuse the same test while leaving the state unchanged. -/
variable (p : Trial) (g : RoundIdx → Stored → ℝ)

structure Test (f : Stored → ℝ) : Prop where
  nonneg : ∀ u, 0 ≤ f u
  start : f (firstAcc p.lut p.addr) ≤ Real.exp (128/3)
  after : ∀ i u, Live p.addr i u → (𝔼 W, f (p.step i u W)) ≤ Real.exp (14331/1000)

def total (R : RingTape) (k : ℕ) :=
  ∑ j ∈ Finset.range k, if h : j < stock.n then g ⟨j,h⟩ (p.state R j) else 0

theorem resample (R : RingTape) (i : RoundIdx) (W : Block) :
    total p g (Function.update R i W) (i.val+1) =
      total p g R i.val + g i (p.state R i.val) := by
  rw [total, Finset.sum_range_succ, dite_eq_left i.isLt, p.state_update _ _ _ le_rfl]
  refine congrArg (· + g i (p.state R i.val)) ?_
  apply Finset.sum_congr rfl
  intro j hj
  rw [p.state_update R i W (Finset.mem_range.mp hj).le]

theorem fee : Real.exp (14331/1000) + 1 ≤ Real.exp (14333/1000) := by
  have hs := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 14331/1000 by norm_num) 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at hs
  rw [show (14333:ℝ)/1000 = 14331/1000 + 2/1000 by norm_num,Real.exp_add]
  nlinarith [Real.add_one_le_exp (2/1000)]

theorem step_bound (hz : ∀ i u, ¬ Live p.addr i u → g i u = 0)
    (R : RingTape) (i : RoundIdx) {f : Stored → ℝ} (hf : Test p f) :
    (𝔼 W, Real.exp (total p g (Function.update R i W) (i.val+1)) *
      f (p.state (Function.update R i W) (i.val+1))) ≤
      Real.exp (total p g R i.val) * Real.exp (g i (p.state R i.val)) *
        Real.exp (14331/1000) + Real.exp (total p g R i.val) * f (p.state R i.val) := by
  simp only [resample,p.state_resample,Real.exp_add,← Finset.mul_expect]
  by_cases h : Live p.addr i (p.state R i.val)
  · exact (mul_le_mul_of_nonneg_left (hf.after i _ h) (by positivity)).trans
      (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (hf.nonneg _)))
  simp only [hz i _ h,Real.exp_zero,mul_one,p.idle R i _ h,Fintype.expect_const]
  exact le_add_of_nonneg_left (by positivity)

theorem mgf (hz : ∀ i u, ¬ Live p.addr i u → g i u = 0)
    (ht : ∀ i, Test p (fun u => Real.exp (g i u)))
    (k : ℕ) (hk : k ≤ stock.n) {f : Stored → ℝ} (hf : Test p f) :
    (𝔼 R, Real.exp (total p g R k) * f (p.state R k)) ≤
      Real.exp (128/3 + k * (14333/1000)) := by
  induction k generalizing f with
  | zero =>
    simp only [total,Finset.range_zero,Finset.sum_empty,Real.exp_zero,one_mul,
      p.state_zero,Fintype.expect_const,Nat.cast_zero,zero_mul,add_zero]
    exact hf.start
  | succ k ih =>
    let i : RoundIdx := ⟨k,hk⟩
    rw [refresh _ i]
    refine (Finset.expect_le_expect fun R _ => step_bound p g hz R i hf).trans ?_
    rw [Finset.expect_add_distrib,← Finset.expect_mul]
    have hv := ih (Nat.le_of_succ_le hk) (ht i)
    have hu := ih (Nat.le_of_succ_le hk) hf
    refine (add_le_add (mul_le_mul_of_nonneg_right hv (Real.exp_pos _).le) hu).trans ?_
    rw [← mul_add_one]
    refine (mul_le_mul_of_nonneg_left fee (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Nat.cast_succ]
    exact Real.exp_le_exp.mpr (by linarith)

end Fine
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
