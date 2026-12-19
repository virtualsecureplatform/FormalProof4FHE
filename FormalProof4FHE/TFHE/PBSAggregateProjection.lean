module
public import FormalProof4FHE.TFHE.PBSAggregateBR
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Aggregate
open Triple.Dormant Energy

theorem rare (p : Trial) :
    (𝔼 R, flag (∃ j, p.omitted j (p.state R j.val))) ≤ 1/2^61 := by
  have h (j : RoundIdx) : (𝔼 R, flag (p.omitted j (p.state R j.val))) ≤ stock.n * (1/2^80:ℝ) :=
    (p.omitted_bound j _ j.isLt.le).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast j.isLt.le) (by norm_num))
  refine (Circuit.Four.sum_bound _ h).trans ?_
  rw [Fintype.card_fin]
  norm_num [stock,tfhepp]

def allowance (l : Limits) (n : ℕ) : ℚ :=
  (((l.low:ℚ) * l.high * (444/1000000) + (1/2+n*logTwoUpper)) / 16384) + (l.low:ℚ)*8192/2^32

variable (p : Trial) (w : RoundIdx → Poly) (n : ℕ)
theorem projection_one (hw : ∀ i j, |w i j| ≤ 1) {b : ℝ} (hb : (∑ i, exponent (w i)) + (1/2 + (n:ℝ) * logTwoUpper) ≤ b) :
    (𝔼 R, flag (b ≤ p.actual w R)) ≤ 1/2^n + 1/2^61 := by
  have ht : (𝔼 R, flag (p.clean R stock.n ∧ b ≤ p.actual w R)) ≤ 1/2^n := by
    apply le_of_mul_le_mul_left _ (Real.exp_pos b)
    rw [Finset.mul_expect]
    refine le_trans ?_ ((p.total_mgf w hw).trans ?_)
    · apply Finset.expect_le_expect
      intro R _
      by_cases h : p.clean R stock.n ∧ b ≤ p.actual w R
      · rw [flag_true h, flag_true h.1, one_mul, mul_one]
        exact Real.exp_le_exp.mpr h.2
      · rw [flag_false h, mul_zero]
        exact mul_nonneg (flag_nonneg _) (Real.exp_pos _).le
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
    have hh : (∑ i, exponent (w i)) + 1/2 + n * Real.log 2 ≤ b := by
      have hl : Real.log 2 ≤ (logTwoUpper:ℝ) := Real.log_two_lt_d9.le.trans (by norm_num [logTwoUpper])
      linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n)]
    simpa only [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]
      using Real.exp_le_exp.mpr hh
  refine le_trans (b := 𝔼 R, (flag (p.clean R stock.n ∧ b ≤ p.actual w R) +
    flag (∃ j, p.omitted j (p.state R j.val)))) ?_ ?_
  · apply Finset.expect_le_expect
    intro R _
    apply flag_union
    intro h
    exact or_iff_not_imp_right.mpr fun hn => ⟨fun j _ hj => hn ⟨j,hj⟩, h⟩
  rw [Finset.expect_add_distrib]
  exact (add_le_add ht (rare p)).trans (by norm_num)

theorem projection_two (hw : ∀ i j, |w i j| ≤ 1) {b : ℝ} (hb : (∑ i, exponent (w i)) + (1/2 + (n:ℝ) * logTwoUpper) ≤ b) :
    (𝔼 R, flag (b ≤ |p.actual w R|)) ≤ 2/2^n + 2/2^61 := by
  have hn (i j) : |(-w) i j| ≤ 1 := by simpa using hw i j
  have hb' : (∑ i, exponent ((-w) i)) + (1/2 + (n:ℝ) * logTwoUpper) ≤ b := by simpa [exponent] using hb
  have he (R : RingTape) : p.actual (-w) R = -p.actual w R := by
    simp only [Trial.actual, Trial.valueAt, Pi.neg_apply, Primitive.score, Int.cast_neg, neg_mul, neg_div,
      Finset.sum_neg_distrib]
  refine le_trans (b := 𝔼 R, (flag (b ≤ p.actual w R) +
    flag (b ≤ p.actual (-w) R))) ?_ ?_
  · apply Finset.expect_le_expect
    intro R _
    rw [he]
    exact flag_union (by rw [abs_eq_max_neg, le_max_iff]; exact id)
  rw [Finset.expect_add_distrib]
  exact (add_le_add (projection_one p w n hw hb) (projection_one p _ n hn hb')).trans (le_of_eq (by ring))

theorem projection_bound {l : Gates.Limits} (h : FitsKey l p.s) :
    (𝔼 R, flag ((allowance l n:ℝ) ≤ |∑ i, ∑ j, (p.trace R).term (i,j)|)) ≤ 2/2^n + 2/2^61 := by
  let b : ℝ := (l.low:ℝ) * l.high * (444/1000000) + (1/2 + (n:ℝ) * logTwoUpper)
  have hb : (∑ i, exponent (p.weights i)) + (1/2 + (n:ℝ) * logTwoUpper) ≤ b := by
    rw [Trial.exponent_sum]
    unfold b
    gcongr
    · exact h.low
    · exact h.high
  refine le_trans ?_ (projection_two p _ n p.weights_le hb)
  apply Finset.expect_le_expect
  intro R _
  rw [Trial.sum_all]
  by_cases hn : b ≤ |p.actual p.weights R|
  · rw [flag_true hn]
    unfold flag
    split <;> norm_num
  have ht := abs_add_le (∑ i, (p.trace R).term (i,0)) (p.actual p.weights R / 16384)
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 16384)] at ht
  rw [flag_false hn]
  refine (flag_false ?_).le
  unfold allowance
  push_cast
  unfold b at hn
  have hl : (lowWeight p.s.key:ℝ) ≤ l.low := by exact_mod_cast h.low
  linarith only [ht, hn, p.body_bound R, hl]


end Aggregate
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
