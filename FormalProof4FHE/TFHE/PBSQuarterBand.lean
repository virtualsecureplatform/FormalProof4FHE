module
public import FormalProof4FHE.TFHE.PBSQuarterGrid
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

theorem band_le (hf : Prefix.full cs 5145) (d : ℕ) :
    price (band cs d) ≤ 1/2^1000 := by
  refine le_trans (b := ∑ _ ∈ band cs d, 1/limit d n) ?_ ?_
  · refine Finset.sum_le_sum fun k hk => ?_
    rw [←one_div]
    exact one_div_le_one_div_of_le (by unfold limit;positivity)
      (Finset.mem_filter.mp hk).2.2
  rw [Finset.sum_const,nsmul_eq_mul]
  have hh : ((band cs d).card:ℝ) ≤ 2^(d*(n-5145)) := by exact_mod_cast band_card cs hf d
  refine (mul_le_mul_of_nonneg_right hh (by unfold limit;positivity : 0 ≤ 1/limit d n)).trans_eq ?_
  rw [limit,pow_add]
  field_simp

def extras := (Finset.range 17).biUnion (band cs)
def paid := short cs ∪ extras cs

theorem subset : paid cs ⊆ Harmonic.residual (requests cs) := by
  apply Finset.union_subset (Finset.filter_subset _ _)
  intro k hk
  obtain ⟨d,_,hd⟩ := Finset.mem_biUnion.mp hk
  exact (Finset.mem_filter.mp hd).1
end Circuit.Quarter
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
