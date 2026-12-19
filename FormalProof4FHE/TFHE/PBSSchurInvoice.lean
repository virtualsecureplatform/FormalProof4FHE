module
public import FormalProof4FHE.TFHE.PBSSchurTerms
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Schur
open Double Triple.Dormant Fiber Smooth Rectangle
abbrev Pages := Suffix → Entry

def potential (x y : Space) := ∏ i, rent (pair x y i)
def price (x y : Space) (p : Pages) := ∏ i, amount (pair x y i) (p i)

theorem weight_pos (x y : Space) : 0 < potential x y :=
  Finset.prod_pos fun _ _ => rent_pos _

theorem price_nonneg (x y : Space) (p : Pages) : 0 ≤ price x y p :=
  Finset.prod_nonneg fun _ _ => amount_pos _ _

theorem total (x y : Space) :
    ∑ p, price x y p ≤ limit^394 * potential x y := by
  unfold price
  rw [← Fintype.prod_sum (κ := fun _ : Suffix => Entry)
    (fun i t => amount (pair x y i) t)]
  refine le_trans (b := ∏ i : Suffix, limit * rent (pair x y i)) ?_ ?_
  · exact Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun t _ => amount_pos (pair x y i) t)
      (fun i _ => sum_amount (pair x y i))
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact le_rfl

def pins (x y : Space) (p : Pages) (z : Pair) :=
  exactAt (fun i => target (pair x y i) (p i) Prod.fst Prod.fst) y z.1 ∧
  exactAt (fun i => target (pair x y i) (p i) (fun j => j.2.1) Prod.snd) x z.2

def row (x y : Space) (z : Pair) := ∑ p, price x y p * flag (pins x y p z)

theorem row_nonneg (x y : Space) (z : Pair) : 0 ≤ row x y z :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (price_nonneg _ _ _) (flag_nonneg _)

theorem unique (x y : Space) (p : Pages) :
    (𝔼 z, flag (pins x y p z)) ≤ (1/2^12608)^2 := by
  have he (z w : Space) : flag (pins x y p (z,w)) =
      flag (exactAt (fun i => target (pair x y i) (p i) Prod.fst Prod.fst) y z) *
      flag (exactAt (fun i => target (pair x y i) (p i) (fun j => j.2.1) Prod.snd) x w) := by
    unfold pins flag
    split_ifs <;> simp_all
  rw [pair_avg,sq]
  simp only [he,←Finset.mul_expect,←Finset.expect_mul]
  exact mul_le_mul (exactAt_bound _ _) (exactAt_bound _ _)
    (Finset.expect_nonneg fun _ _ => flag_nonneg _) (by positivity)

set_option exponentiation.threshold 50000 in
theorem row_sum (x y : Space) : (𝔼 z, row x y z) ≤ 1/2^2646 * potential x y := by
  unfold row
  rw [Finset.expect_sum_comm]
  simp only [←Finset.mul_expect]
  refine (Finset.sum_le_sum (fun p _ =>
    mul_le_mul_of_nonneg_left (Schur.unique x y p) (price_nonneg x y p))).trans ?_
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (total x y) (by positivity)).trans ?_
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (weight_pos _ _).le
  norm_num [limit]

end Circuit.Schur
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
