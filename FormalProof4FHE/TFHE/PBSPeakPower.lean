module
public import FormalProof4FHE.TFHE.PBSPeakPacking
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Peak
open Triple.Dormant
def series (b r : ℕ) := (b^r-1)/(b-1)

theorem geom {b : ℕ} (h : 1 < b) (r : ℕ) :
    (∑ i : Fin r, b^i.val) = series b r := by
  rw [series,Fin.sum_univ_eq_sum_range (fun i => b^i),← geom_sum_mul_of_one_le h.le,
    Nat.mul_div_cancel _ (by omega)]

abbrev Wide (n r : ℕ) := Fin (r+1) × Box n

def score {n r : ℕ} (p : Wide n r) := p.1.val + total p.2

theorem generating {b : ℕ} (h : 1 < b) (n r : ℕ) :
    (∑ p : Wide n r, b^score p) = series b (r+1) * (series b 32)^n := by
  have hc : (∑ v : Box n, b^total v) = (series b 32)^n := by
    rw [←geom h]
    have hu := Fintype.prod_sum (fun (_ : Fin n) (i : Fin 32) => b^i.val)
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      Finset.prod_pow_eq_pow_sum] at hu
    exact hu.symm
  rw [Fintype.sum_prod_type]
  simp only [score,pow_add,←Finset.mul_sum,←Finset.sum_mul,hc,geom h]

theorem window_count (n r k : ℕ) :
    window r (count n) k = ∑ p : Wide n r, if score p = k then 1 else 0 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => ?_
  unfold score
  simp only
  split_ifs <;> omega

theorem compute {b : ℕ} (h : 1 < b) (n r k : ℕ)
    (hb : (r+1)*32^n < b) :
    window r (count n) k =
      (series b (r+1) * (series b 32)^n / b^k) % b := by
  have hu : Fintype.card (Wide n r) < b := by
    rw [Fintype.card_prod,Fintype.card_fun]
    simpa only [Fintype.card_fin] using hb
  rw [window_count,packed score hu, generating h]
end Circuit.Peak
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
