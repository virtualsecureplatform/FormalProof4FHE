module
public import FormalProof4FHE.TFHE.PBSDenseEnergy
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Dense
open Triple.Dormant Energy Tilt Circuit
set_option exponentiation.threshold 2048
def bound : ℚ := 6*630*358000

def overflow (s : Setup stock) (t : Twiddles) (c : ℤ) (lut : LUT) (x : Errors stock) :=
  ∃ z : Bool × Fin 3, 630 * 358000 < ∑ i, row z.2 (s.diff (backend t s) c x lut i z.1)

theorem bounded (s : Setup stock) (t : Twiddles) (c : ℤ) (lut : LUT)
    (x : Tape stock) (h : ¬overflow s t c lut (words x)) :
    squares (weight s t c lut) (brTerms stock) x ≤ (bound:ℝ) := by
  rw [squares,reindex,Finset.sum_comm]
  refine le_trans (b := ∑ _ : Bool, ∑ _ : Fin stock.levels, (630:ℝ)*358000) ?_ ?_
  · refine Finset.sum_le_sum fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun r _ => ?_
    simp only [row_eq]
    exact le_of_not_gt fun hg => h ⟨(b,r),hg⟩
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul]
  norm_num [stock,tfhepp,bound]


variable (s : Setup stock) (t : Twiddles) (v : Vector) (j : Fin 2048)
  (rows : RowLaws stock)

def badPath (p : Trial) (R : RingTape) :=
  (∃ k, p.omitted k (p.state R k.val)) ∨ heavy p R

def discarded (R : RingTape) (r : RowWords) :=
  badPath (reference s v j (keyErrors r) t) R

theorem discard_bound (ha : ActiveKey s) :
    (𝔼 R, (rowDist rows).real (Set.ofPred (discarded s t v j R))) ≤ 1/2^1005 + 6/2^151 := by
  apply Coupled.avg_flag _ _ (by positivity)
  intro r
  let p := reference s v j (keyErrors r) t
  have hk : ActiveKey p.s := ha
  have hb := add_le_add (Dense.rare p) (heavy_bound p hk)
  rw [← Finset.expect_add_distrib] at hb
  exact (Finset.expect_le_expect fun R _ => flag_union id).trans hb

end Dense
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
