module
public import FormalProof4FHE.TFHE.PBSQuarterGain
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

def scale := ∏ j, gain (k j)

theorem gain_pos (a : Z) : 0 < gain a := lt_of_lt_of_le zero_lt_one (lower a)

theorem scale_pos : 0 < scale k := Finset.prod_pos fun _ _ => gain_pos _

theorem dense (hk : basic k) : (37/10:ℝ)^(Sparse.supp k).card ≤ scale k := by
  have hh : (37/10:ℝ)^(Sparse.supp k).card =
      ∏ j, if k j ≠ 0 then (37/10:ℝ) else 1 := by
    rw [←Finset.prod_filter,Finset.prod_const]
    rfl
  rw [hh]
  apply Finset.prod_le_prod₀
  · intro j _
    split <;> norm_num
  intro j _
  split
  · exact strong _ (hk j) ‹_›
  exact lower _

def price (A : Finset (Tuple n)) := ∑ k ∈ A, (scale k)⁻¹

theorem short_price (hf : Prefix.full cs 5145) (hn : n ≤ 5517)
    (hs : ¬Sparse.small cs 922) :
    price (short cs) ≤ 2^744 * (1/(37/10:ℝ)^923) := by
  refine le_trans (b := ∑ _ ∈ short cs, 1/(37/10:ℝ)^923) ?_ ?_
  · refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨hk,hb⟩ := Finset.mem_filter.mp hk
    have hh : 923 ≤ (Sparse.supp k).card := lt_of_not_ge (show ¬(Sparse.supp k).card ≤ 922
      from fun h => hs ⟨k,hk,h⟩)
    rw [←one_div]
    exact one_div_le_one_div_of_le (by positivity)
      ((pow_le_pow_right₀ (by norm_num) hh).trans (dense k hb))
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count cs hf hn) (by positivity)
end Circuit.Quarter
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
