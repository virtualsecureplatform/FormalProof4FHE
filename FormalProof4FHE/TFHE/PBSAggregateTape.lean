module
public import FormalProof4FHE.TFHE.PBSAggregateRow
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Aggregate
open Triple.Dormant Energy

variable (p : Trial) (b : Bool) (r : Fin 3)

/-- The first live operation can have arbitrary digits. Each subsequent
live operation can use the block sampled at the preceding live operation.
An idle step has zero cost and preserves the test on the current state. -/
structure Test (g : Stored → ℝ) : Prop where
  nonneg : ∀ u, 0 ≤ g u
  start : g (firstAcc p.lut p.addr) ≤ Real.exp 64
  after : ∀ i u, Live p.addr i u → (𝔼 W, g (p.step i u W)) ≤ Real.exp (2361/100)

theorem test_value (ha : ActiveKey p.s) (j : RoundIdx) :
    Test p (fun u => Real.exp (value p b r j u)) :=
  ⟨fun _ => (Real.exp_pos _).le, Real.exp_le_exp.mpr (row_max r _), value_mean p b r ha j⟩

def total (R : RingTape) (k : ℕ) :=
  ∑ j ∈ Finset.range k, if h : j < stock.n then value p b r ⟨j,h⟩ (p.state R j) else 0

theorem resample (R : RingTape) (i : RoundIdx) (W : Block) :
    total p b r (Function.update R i W) (i.val+1) =
      total p b r R i.val + value p b r i (p.state R i.val) := by
  rw [total, Finset.sum_range_succ, dite_eq_left i.isLt, p.state_update _ _ _ le_rfl]
  refine congrArg (· + value p b r i (p.state R i.val)) ?_
  apply Finset.sum_congr rfl
  intro j hj
  rw [p.state_update R i W (Finset.mem_range.mp hj).le]

theorem fee : Real.exp (2361/100) + 1 ≤ Real.exp (2362/100) := by
  have hs := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 2361/100 by norm_num) 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at hs
  rw [show (2362:ℝ)/100 = 2361/100 + 1/100 by norm_num, Real.exp_add]
  nlinarith [Real.add_one_le_exp (1/100)]

theorem step_bound (R : RingTape) (i : RoundIdx) {g : Stored → ℝ} (hg : Test p g) :
    (𝔼 W, Real.exp (total p b r (Function.update R i W) (i.val+1)) *
      g (p.state (Function.update R i W) (i.val+1))) ≤
      Real.exp (total p b r R i.val) * Real.exp (value p b r i (p.state R i.val)) *
        Real.exp (2361/100) + Real.exp (total p b r R i.val) * g (p.state R i.val) := by
  simp only [resample,p.state_resample,Real.exp_add,← Finset.mul_expect]
  by_cases h : Live p.addr i (p.state R i.val)
  · exact (mul_le_mul_of_nonneg_left (hg.after i _ h) (by positivity)).trans
      (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (hg.nonneg _)))
  simp only [value_zero p b r i _ h,Real.exp_zero,mul_one,p.idle R i _ h,Fintype.expect_const]
  exact le_add_of_nonneg_left (by positivity)

theorem mgf (ha : ActiveKey p.s) (k : ℕ) (hk : k ≤ stock.n) {g : Stored → ℝ} (hg : Test p g) :
    (𝔼 R, Real.exp (total p b r R k) * g (p.state R k)) ≤
      Real.exp (64 + k * (2362/100)) := by
  induction k generalizing g with
  | zero =>
    simp only [total,Finset.range_zero,Finset.sum_empty,Real.exp_zero,one_mul,
      p.state_zero,Fintype.expect_const,Nat.cast_zero,zero_mul,add_zero]
    exact hg.start
  | succ k ih =>
    let i : RoundIdx := ⟨k,hk⟩
    rw [refresh _ i]
    refine (Finset.expect_le_expect (fun R _ => step_bound p b r R i hg)).trans ?_
    rw [Finset.expect_add_distrib,← Finset.expect_mul]
    have hv := ih (Nat.le_of_succ_le hk) (test_value p b r ha i)
    have ht := ih (Nat.le_of_succ_le hk) hg
    refine (add_le_add (mul_le_mul_of_nonneg_right hv (Real.exp_pos _).le) ht).trans ?_
    rw [← mul_add_one]
    refine (mul_le_mul_of_nonneg_left fee (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Nat.cast_succ]
    exact Real.exp_le_exp.mpr (by linarith)

theorem tail (ha : ActiveKey p.s) :
    (𝔼 R, flag (630 * 390000 < ∑ i, row r (diff p R i b))) ≤ 1/2^70 := by
  have hg : Test p (fun _ => 1) :=
    ⟨fun _ => zero_le_one,Real.one_le_exp (by norm_num),
     fun _ _ _ => by rw [Fintype.expect_const]; exact Real.one_le_exp (by norm_num)⟩
  have hm := mgf p b r ha _ le_rfl hg
  simp only [mul_one] at hm
  apply exp_tail _ hm (b := 630*390000/16384)
  · intro R h
    rw [total,← Fin.sum_univ_eq_sum_range]
    simp only [Fin.isLt,dite_eq_left,value,← Finset.sum_div]
    exact div_le_div_of_nonneg_right h.le (by norm_num)
  · rw [show stock.n = 630 from rfl]
    push_cast
    linarith [Real.log_two_lt_d9]

def heavy (R : RingTape) := ∃ z : Bool × Fin 3, 630 * 390000 < ∑ i, row z.2 (diff p R i z.1)

theorem heavy_bound (ha : ActiveKey p.s) : (𝔼 R, flag (heavy p R)) ≤ 6/2^70 := by
  refine (Circuit.Four.sum_bound (fun (z : Bool × Fin 3) R =>
    630 * 390000 < ∑ i, row z.2 (diff p R i z.1)) (fun z => tail p z.1 z.2 ha)).trans ?_
  norm_num

end Aggregate
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
