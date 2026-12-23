module
public import FormalProof4FHE.TFHE.PBSDyadicEnergy
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Dyadic
open Triple.Dormant Energy
set_option exponentiation.threshold 2048
variable (n : ℕ)
def bound : ℚ := 6*cutoff n

def overflow (s : Setup stock) (t : Twiddles) (c : ℤ) (lut : LUT) (x : Errors stock) :=
  ∃ z : Bool × Fin 3, (cutoff n:ℝ) < ∑ i, row z.2 (s.diff (backend t s) c x lut i z.1)

theorem bounded (s : Setup stock) (t : Twiddles) (c : ℤ) (lut : LUT)
    (x : Tape stock) (h : ¬overflow n s t c lut (words x)) :
    squares (weight s t c lut) (brTerms stock) x ≤ (bound n:ℝ) := by
  rw [squares,reindex,Finset.sum_comm]
  refine le_trans (b := ∑ _ : Bool, ∑ _ : Fin stock.levels, (cutoff n:ℝ)) ?_ ?_
  · refine Finset.sum_le_sum fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun r _ => ?_
    simp only [row_eq]
    exact le_of_not_gt fun hg => h ⟨(b,r),hg⟩
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul]
  norm_num [stock,tfhepp,bound]
  linarith


variable (s : Setup stock) (t : Twiddles) (v : Vector) (j : Fin 2048)
  (rows : RowLaws stock)

def badPath (p : Trial) (R : RingTape) :=
  (∃ k, p.omitted k (p.state R k.val)) ∨ heavy n p R

def discarded (R : RingTape) (r : RowWords) :=
  badPath n (reference s v j (keyErrors r) t) R

theorem discard_bound (ha : ActiveKey s) :
    (𝔼 R, (rowDist rows).real (Set.ofPred (discarded n s t v j R))) ≤ 1/2^1005 + 6/2^(n+3) := by
  apply Coupled.avg_flag _ _ (by positivity)
  intro r
  let p := reference s v j (keyErrors r) t
  have hk : ActiveKey p.s := ha
  have hb := add_le_add (Dense.rare p) (heavy_bound n p hk)
  rw [← Finset.expect_add_distrib] at hb
  exact (Finset.expect_le_expect fun R _ => flag_union id).trans hb

theorem discard (hn : n ≤ 1003) (ha : ActiveKey s) :
    (𝔼 R, (rowDist rows).real (Set.ofPred (discarded n s t v j R))) ≤ 1/2^n := by
  refine (discard_bound n s t v j rows ha).trans ?_
  have he : (1:ℝ)/2^1005 ≤ 1/2^(n+2) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine (add_le_add_left he _).trans ?_
  rw [pow_add,pow_add]
  field_simp
  norm_num
end Circuit.Dyadic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
