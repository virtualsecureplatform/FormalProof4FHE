module
public import FormalProof4FHE.TFHE.PBSRelationBandsPrice
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.RelationBands
open Double Triple.Dormant Transcript Harmonic
variable {n : ℕ}
open scoped Classical
open Quarter (scale price grid scale_pos remainder)
variable (cs : Fin n → Cipher) (q : Tuple n)
set_option exponentiation.threshold 18000

def limit (d : ℕ) := (2:ℝ)^(d * Greedy.gaps cs + pad n)

def band (d : ℕ) := (Harmonic.residual (requests cs)).filter
  fun k => Quarter.grid d k ∧ limit cs d ≤ scale k

theorem card (d : ℕ) : (band cs d).card ≤ 2^(d * Greedy.gaps cs) :=
  (Finset.card_le_card (show band cs d ⊆ (Harmonic.residual (requests cs)).filter (Quarter.grid d)
    from fun _ h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,
      (Finset.mem_filter.mp h).2.1⟩)).trans (Greedy.grid cs d)

theorem charge (d : ℕ) : Quarter.price (band cs d) ≤ threshold n := by
  refine le_trans (b := ∑ _ ∈ band cs d, 1/limit cs d) ?_ ?_
  · refine Finset.sum_le_sum fun k hk => ?_
    rw [←one_div]
    exact one_div_le_one_div_of_le (by unfold limit;positivity)
      (Finset.mem_filter.mp hk).2.2
  rw [Finset.sum_const,nsmul_eq_mul]
  have hh : ((band cs d).card:ℝ) ≤ 2^(d * Greedy.gaps cs) := by exact_mod_cast card cs d
  refine (mul_le_mul_of_nonneg_right hh (by unfold limit;positivity : 0 ≤ 1/limit cs d)).trans_eq ?_
  rw [limit,threshold,pow_add]
  field_simp

def paid := (Finset.range 17).biUnion (band cs)
def unpaid := Quarter.remainder paid cs

theorem subset : paid cs ⊆ Harmonic.residual (requests cs) := by
  intro k hk
  obtain ⟨d,_,hd⟩ := Finset.mem_biUnion.mp hk
  exact (Finset.mem_filter.mp hd).1
end Circuit.RelationBands
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
