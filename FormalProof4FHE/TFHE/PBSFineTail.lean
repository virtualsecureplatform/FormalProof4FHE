module
public import FormalProof4FHE.TFHE.PBSFineTape
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Fine
open Triple.Dormant Energy

variable (p : Trial) (b : Bool) (r : Fin 3)

def value (j : RoundIdx) (u : Stored) := row r (difference p.addr j u b) / 24576

theorem value_zero (j : RoundIdx) (old : Stored) (h : ¬ Live p.addr j old) :
    value p b r j old = 0 := by
  have hz (i : Index) : signedDigit 6 3 (difference p.addr j old b i) r = 0 :=
    not_ne_iff.mp (fun hn => h ⟨(b,r),i,hn⟩)
  simp [value,row,hz]

theorem value_test (ha : ActiveKey p.s) (j : RoundIdx) :
    Test p (fun u => Real.exp (value p b r j u)) where
  nonneg _ := (Real.exp_pos _).le
  start := by
    apply Real.exp_le_exp.mpr
    rw [value]
    linarith only [Aggregate.row_max r
      (difference p.addr j (firstAcc p.lut p.addr) b)]
  after i old hl := by
    by_cases hr : angle p.addr j % 2048 = 0
    · have hz (u : Stored) : ¬ Live p.addr j u := by
        rintro ⟨z,k,h⟩
        apply h
        rw [digits,diff_trivial _ _ _ hr]
        change signedDigit 6 3 0 z.2 = 0
        exact signedDigit_zero 6 3 (by decide) _
      have hz' (u) := value_zero p b r j u (hz u)
      simp only [hz',Real.exp_zero,Fintype.expect_const]
      exact Real.one_le_exp (by norm_num)
    cases b
    · exact row_mgf (Aggregate.twice_grid (advance_spreads p.t p.s p.x p.addr i j old hl hr)) r
    exact row_mgf (Body.advance_spreads p.t p.s p.x p.addr i j old ha hl hr) r

theorem tail (ha : ActiveKey p.s) :
    (𝔼 R, flag (630 * 356000 < ∑ i, row r (diff p R i b))) ≤ 1/2^76 := by
  have hf : Test p (fun _ => 1) :=
    ⟨fun _ => zero_le_one,Real.one_le_exp (by norm_num),
     fun _ _ _ => by rw [Fintype.expect_const]; exact Real.one_le_exp (by norm_num)⟩
  have hm := mgf p (value p b r) (value_zero p b r) (value_test p b r ha) _ le_rfl hf
  simp only [mul_one] at hm
  apply exp_tail _ hm (b := 630*356000/24576)
  · intro R h
    rw [total,← Fin.sum_univ_eq_sum_range]
    simp only [Fin.isLt,dite_eq_left,value,← Finset.sum_div]
    exact div_le_div_of_nonneg_right h.le (by norm_num)
  · rw [show stock.n = 630 from rfl]
    push_cast
    linarith [Real.log_two_lt_d9]

def heavy (R : RingTape) := ∃ z : Bool × Fin 3, 630 * 356000 < ∑ i, row z.2 (diff p R i z.1)

theorem heavy_bound (ha : ActiveKey p.s) : (𝔼 R, flag (heavy p R)) ≤ 6/2^76 := by
  refine (Circuit.Four.sum_bound (fun (z : Bool × Fin 3) R =>
    630 * 356000 < ∑ i, row z.2 (diff p R i z.1)) (fun z => tail p z.1 z.2 ha)).trans ?_
  norm_num

end Fine
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
