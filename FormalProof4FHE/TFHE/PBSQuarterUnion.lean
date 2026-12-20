module
public import FormalProof4FHE.TFHE.PBSQuarterBand
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Quarter
open Double Triple.Dormant Transcript Harmonic
variable {n : ℕ}
open scoped Classical


variable (cs : Fin n → Cipher) (p : ℕ) (k : Tuple n)
set_option exponentiation.threshold 18000

theorem plus (A B : Finset (Tuple n)) : price (A ∪ B) ≤ price A + price B := by
  unfold price
  rw [←Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => inv_nonneg.mpr (scale_pos i).le)

theorem bands (hf : Prefix.full cs 5145) (d : ℕ) :
    price ((Finset.range d).biUnion (band cs)) ≤ d * (1/2^1000) := by
  induction d with
  | zero => simp [price]
  | succ d ih =>
    rw [Finset.range_add_one,Finset.biUnion_insert,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact (plus _ _).trans (add_le_add (band_le cs hf d) ih)

def totalCost : ℝ := tariff + 17 * (1/2^1000)

theorem covered (hf : Prefix.full cs 5145) (hn : n ≤ 5517) (hs : ¬Sparse.small cs 922) :
    price (paid cs) ≤ totalCost := by
  refine (plus _ _).trans (add_le_add (short_price cs hf hn hs) ?_)
  exact_mod_cast bands cs hf 17

theorem numeric_total (hn : n ≤ 5517) : 630 * (totalCost * (9/8)^n) ≤ 1/2^47 := by
  have ht : (9/8:ℝ)^n ≤ 2^938 := (pow_le_pow_right₀ (by norm_num) hn).trans (by norm_num)
  rw [totalCost,add_mul,mul_add]
  refine (add_le_add (pay hn) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 17*(1/2^1000)))
    (by norm_num : (0:ℝ) ≤ 630))).trans ?_
  norm_num
end Circuit.Quarter
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
