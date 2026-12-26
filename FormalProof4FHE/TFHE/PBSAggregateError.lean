module
public import FormalProof4FHE.TFHE.PBSAggregateTape
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Aggregate
open Triple.Dormant Energy

def bound : ℚ := 6*630*390000
def proxy : ℚ := bound * stock.bkSD^2

def overflow (s : Setup stock) (t : Twiddles) (c : ℤ) (lut : LUT) (x : Errors stock) :=
  ∃ z : Bool × Fin 3, 630 * 390000 < ∑ i, row z.2 (s.diff (backend t s) c x lut i z.1)

theorem bounded (s : Setup stock) (t : Twiddles) (c : ℤ) (lut : LUT)
    (x : Tape stock) (h : ¬overflow s t c lut (words x)) :
    squares (weight s t c lut) (brTerms stock) x ≤ (bound:ℝ) := by
  rw [squares,reindex,Finset.sum_comm]
  refine le_trans (b := ∑ _ : Bool, ∑ _ : Fin stock.levels, (630:ℝ)*390000) ?_ ?_
  · refine Finset.sum_le_sum fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun r _ => ?_
    simp only [row_eq]
    exact le_of_not_gt fun hg => h ⟨(b,r),hg⟩
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul]
  norm_num [stock,tfhepp,bound]

variable (s : Setup stock) (t : Twiddles) (c : ℤ) (lut : LUT)
variable (ν : Measure ℝ) [IsProbabilityMeasure ν] (laws : RowLaws stock)
variable (bits : ℕ)

theorem signed_row (a : ℝ) :
    (samplingLaw stock ν laws).real
      {x | ((bits+2:ℕ):ℝ) * Real.log 2 ≤ Energy.score (weight s t c lut) noise stock.bkSD a (brTerms stock) x}
      ≤ 1/2^(bits+2) := by
  refine Energy.tail (bits+2) (weight_meas s t c lut) noise_meas ?_ a (fresh s t c lut ν laws a)
  intro j hj
  have h := drawLaw (ν := ν) laws (ringSlot j ())
  rw [ringSlot, dite_eq_left hj] at h
  unfold noise
  rw [ringSlot, dite_eq_left hj]
  exact laws.br.draw h

theorem reserve_row {q : ℚ} (ok : fits bits q proxy = true) :
    ∃ a : ℝ, 0 < a ∧
      ((bits+2:ℕ):ℝ) * Real.log 2 ≤ a*(1/8-(q:ℝ)) - (stock.bkSD:ℝ)^2 * a^2 * (bound:ℝ) / 2 := by
  obtain ⟨_,hr,hp,hq⟩ := of_decide_eq_true ok
  have hpos : (0:ℝ) < proxy := by exact_mod_cast hp
  have hrad : (q:ℝ) < 1/8 := by simpa using (Rat.cast_lt (K := ℝ)).mpr hr
  have h := (Rat.cast_le (K := ℝ)).mpr hq
  push_cast at h
  have hl : Real.log 2 ≤ (logTwoUpper:ℝ) := Real.log_two_lt_d9.le.trans (by norm_num [logTwoUpper])
  have hh : 2*(proxy:ℝ)*(((bits:ℝ)+2)*Real.log 2) ≤ (1/8-(q:ℝ))^2 :=
    le_trans (by gcongr) h
  have he : (proxy:ℝ) = (bound:ℝ) * (stock.bkSD:ℝ)^2 := by
    unfold proxy; push_cast; rfl
  refine ⟨(1/8-(q:ℝ))/proxy, div_pos (by linarith) hpos, ?_⟩
  rw [show (stock.bkSD:ℝ)^2 * ((1/8-(q:ℝ))/proxy)^2 * (bound:ℝ) =
    (proxy:ℝ)*((1/8-(q:ℝ))/proxy)^2 by rw [he]; ring]
  push_cast
  field_simp
  linarith

theorem controlled {q : ℚ} (ok : fits bits q proxy = true) :
    (samplingLaw stock ν laws).real {x |
      1/8-(q:ℝ) ≤ |sum (weight s t c lut) noise (brTerms stock) x| ∧
        ¬ overflow s t c lut (words x)} ≤ 1/2^(bits+2) + 1/2^(bits+2) := by
  obtain ⟨a,ha,hr⟩ := reserve_row bits ok
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add (signed_row s t c lut ν laws bits a) (signed_row s t c lut ν laws bits (-a))))
  rintro x ⟨hs,hg⟩
  have he := bounded s t c lut x hg
  have hp := mul_le_mul_of_nonneg_left he
    (by positivity : (0:ℝ) ≤ (stock.bkSD:ℝ)^2*a^2)
  rcases le_abs.mp hs with h|h
  · left
    exact hr.trans (sub_le_sub (mul_le_mul_of_nonneg_left h ha.le) (by linarith only [hp]))
  · right
    simp only [Set.mem_ofPred_eq, Energy.score, neg_sq, neg_mul]
    linarith only [hr,hp,mul_le_mul_of_nonneg_left h ha.le]

end Aggregate
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
