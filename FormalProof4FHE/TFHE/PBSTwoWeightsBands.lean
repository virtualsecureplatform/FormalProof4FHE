module
public import FormalProof4FHE.TFHE.PBSTwoWeightsSigned
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.TwoWeights
open Double Triple.Dormant Transcript Harmonic
variable {n : ℕ}
open scoped Classical
variable (w : Weight)
open Quarter (grid)
variable (cs : Fin n → Cipher) (q : Tuple n)
set_option exponentiation.threshold 18000

def allowance (n : ℕ) := 1/(2^63*(1+w.val)^n)

def limit (d : ℕ) := (2:ℝ)^(d * Greedy.gaps cs) * (2^63*(1+w.val)^n)

theorem positive_base : 0 < 1+w.val := add_pos_of_pos_of_nonneg zero_lt_one w.property.1

theorem allowance_pos : 0 < allowance w n := by
  have he := positive_base w
  unfold allowance
  positivity

def band (d : ℕ) := (Harmonic.residual (requests cs)).filter
  fun k => Quarter.grid d k ∧ limit w cs d ≤ scale w k

theorem card (d : ℕ) : (band w cs d).card ≤ 2^(d * Greedy.gaps cs) :=
  (Finset.card_le_card (show band w cs d ⊆ (Harmonic.residual (requests cs)).filter (Quarter.grid d)
    from fun _ h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,
      (Finset.mem_filter.mp h).2.1⟩)).trans (Greedy.grid cs d)

theorem band_cost (d : ℕ) : price w (band w cs d) ≤ allowance w n := by
  have hw := positive_base w
  refine le_trans (b := ∑ _ ∈ band w cs d, 1/limit w cs d) ?_ ?_
  · refine Finset.sum_le_sum fun k hk => ?_
    rw [←one_div]
    exact one_div_le_one_div_of_le (by unfold limit;positivity)
      (Finset.mem_filter.mp hk).2.2
  rw [Finset.sum_const,nsmul_eq_mul]
  have hh : ((band w cs d).card:ℝ) ≤ 2^(d * Greedy.gaps cs) := by exact_mod_cast card w cs d
  refine (mul_le_mul_of_nonneg_right hh (by unfold limit;positivity : 0 ≤ 1/limit w cs d)).trans_eq ?_
  rw [limit,allowance]
  field_simp


def paid := (Finset.range 17).biUnion (band w cs)
def main := Quarter.remainder (paid w) cs

theorem subset : main w cs ⊆ Harmonic.residual (requests cs) := Finset.filter_subset _ _
end Circuit.TwoWeights
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
