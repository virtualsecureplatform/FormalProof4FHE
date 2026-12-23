module
public import FormalProof4FHE.TFHE.PBSDenseOmit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Dense
open Triple.Dormant Energy Tilt Circuit
open Fine (value value_zero value_test)
variable (p : Trial) (b : Bool) (r : Fin 3)

theorem tail (ha : ActiveKey p.s) :
    (𝔼 R, flag (630 * 358000 < ∑ i, row r (diff p R i b))) ≤ 1/2^151 := by
  have hf : Fine.Test p (fun _ => 1) :=
    ⟨fun _ => zero_le_one,Real.one_le_exp (by norm_num),
     fun _ _ _ => by rw [Fintype.expect_const]; exact Real.one_le_exp (by norm_num)⟩
  have hm := Fine.mgf p (value p b r) (value_zero p b r) (value_test p b r ha) _ le_rfl hf
  simp only [mul_one] at hm
  apply exp_tail _ hm (b := 630*358000/24576)
  · intro R h
    rw [Fine.total,← Fin.sum_univ_eq_sum_range]
    simp only [Fin.isLt,dite_eq_left,Fine.value,← Finset.sum_div]
    exact div_le_div_of_nonneg_right h.le (by norm_num)
  · rw [show stock.n = 630 from rfl]
    push_cast
    linarith [Real.log_two_lt_d9]

def heavy (R : RingTape) := ∃ z : Bool × Fin 3, 630 * 358000 < ∑ i, row z.2 (diff p R i z.1)

theorem heavy_bound (ha : ActiveKey p.s) : (𝔼 R, flag (heavy p R)) ≤ 6/2^151 := by
  refine (Circuit.Four.sum_bound (fun (z : Bool × Fin 3) R =>
    630 * 358000 < ∑ i, row z.2 (diff p R i z.1)) (fun z => tail p z.1 z.2 ha)).trans ?_
  norm_num

end Dense
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
