module
public import FormalProof4FHE.TFHE.PBSFoldedList
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Folded
open Double Triple.Dormant Fiber Smooth
set_option exponentiation.threshold 20000
open Pivot (Site Col parts radix Data local_size total_size)

def size (m : ℕ) : ℝ := 2^5516 * (3/4)^(5516-m)
abbrev Entries (m : ℕ) := Fin ⌊size m⌋₊

/-- One charge per additional request, prior to any rounding of
the number of possible responses to a power of four. -/
def price (m : ℕ) : ℝ := 2^40 * (181/209)^(5516-m)

theorem positive (m : ℕ) : 0 < price m := by unfold price;positivity

theorem capacity (m : ℕ) :
    (Fintype.card (Entries m) : ℝ) ≤ price m ^ 2 * 2^5436 := by
  rw [Fintype.card_fin]
  refine (Nat.floor_le (by unfold size;positivity : 0 ≤ size m)).trans ?_
  rw [price,mul_pow,←pow_mul (181/209:ℝ),mul_comm (5516-m),pow_mul (181/209:ℝ),mul_right_comm]
  unfold size
  refine mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    (by positivity) (by positivity)

theorem bound {n m : ℕ} (hn : n ≤ m) (hh : n ≤ 5516) :
    (9/4:ℝ)^2758 * (4/3)^n ≤ size m := by
  have he : (9/4:ℝ)^2758 * (4/3)^n = size n := by
    unfold size
    rw [← eq_div_iff (by positivity : (4/3:ℝ)^n ≠ 0),div_eq_mul_inv _ ((4/3:ℝ)^n),
      ← inv_pow,show (4/3:ℝ)⁻¹ = 3/4 by norm_num,mul_assoc,← pow_add,Nat.sub_add_cancel hh]
    norm_num
  rw [he]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (Nat.sub_le_sub_left hn _)) (by positivity)

theorem count (U : Finset Col) (m : ℕ) (hn : U.card ≤ m) :
    Fintype.card (Data U) ≤ Fintype.card (Entries m) := by
  have hh : U.card ≤ 5516 := (Finset.card_le_univ U).trans (by
    simp only [Col,Site,Fintype.card_prod,Fintype.card_fin];decide)
  have hu (j : Site) : 0 ≤ (radix (parts U j):ℝ) := Nat.cast_nonneg _
  have hr := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun j _ => hu j) (fun j _ => local_size (parts U j))
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Finset.prod_pow_eq_pow_sum,
    total_size,show Fintype.card Site = 2758 by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin];rfl] at hr
  rw [Fintype.card_fin]
  refine Nat.le_floor ?_
  simp only [Data,Fintype.card_pi,Fintype.card_fin,Nat.cast_prod]
  exact hr.trans (bound hn hh)
end Circuit.Folded
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
