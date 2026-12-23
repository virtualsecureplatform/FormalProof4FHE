module
public import FormalProof4FHE.TFHE.PBSDyadicPremium
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Dyadic
open Triple.Dormant Energy
open Fine (value value_zero value_test)

/-- Total squared energy for one polynomial over the entire rotation.
The cutoff can be tuned independently of the signed moment. -/
def cutoff (n : ℕ) : ℚ :=
  (128/3 + 630*(14333/1000) + ((n:ℚ)+3)*logTwoUpper)*24576

variable (n : ℕ) (p : Trial) (b : Bool) (r : Fin 3)

theorem tail (ha : ActiveKey p.s) :
    (𝔼 R, flag ((cutoff n:ℝ) < ∑ i, row r (diff p R i b))) ≤ 1/2^(n+3) := by
  have hf : Fine.Test p (fun _ => 1) :=
    ⟨fun _ => zero_le_one,Real.one_le_exp (by norm_num),
     fun _ _ _ => by rw [Fintype.expect_const]; exact Real.one_le_exp (by norm_num)⟩
  have hm := Fine.mgf p (value p b r) (value_zero p b r) (value_test p b r ha) _ le_rfl hf
  simp only [mul_one] at hm
  apply exp_tail _ hm (b := (cutoff n:ℝ)/24576)
  · intro R h
    rw [Fine.total,← Fin.sum_univ_eq_sum_range]
    simp only [Fin.isLt,dite_eq_left,Fine.value,← Finset.sum_div]
    exact div_le_div_of_nonneg_right h.le (by norm_num)
  · rw [show stock.n = 630 from rfl]
    push_cast
    have hl : Real.log 2 ≤ (logTwoUpper:ℝ) :=
      Real.log_two_lt_d9.le.trans (by norm_num [logTwoUpper])
    unfold cutoff
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (n:ℝ)+3)]

def heavy (R : RingTape) := ∃ z : Bool × Fin 3, (cutoff n:ℝ) < ∑ i, row z.2 (diff p R i z.1)

theorem heavy_bound (ha : ActiveKey p.s) : (𝔼 R, flag (heavy n p R)) ≤ 6/2^(n+3) := by
  refine (Circuit.Four.sum_bound (fun (z : Bool × Fin 3) R =>
    (cutoff n:ℝ) < ∑ i, row z.2 (diff p R i z.1)) (fun z => tail n p z.1 z.2 ha)).trans ?_
  norm_num [div_eq_mul_inv]
end Circuit.Dyadic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
