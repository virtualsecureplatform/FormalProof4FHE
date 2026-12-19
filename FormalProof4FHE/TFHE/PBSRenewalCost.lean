module
public import FormalProof4FHE.TFHE.PBSRenewalReference
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Renewal
open Triple.Dormant Energy
open Merge (keys incident comparison keep state alert intended initialCost start)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool) (d : ℕ)
  (q : Dyadic.Rate) (n : ℕ)
local notation "μ" => keys rows
local notation "ν" => inputLaw rows 1

theorem rate (hd : 42 ≤ d) (hn : n ≤ 1003) (i : ℕ) (a : ℝ) :
    2*a * ((μ).prod ν).real (Set.ofPred (incident t b d i)) ≤
      Merge.energy rows t b d i + a^2 * bill d q n := by
  have h := comparison μ ν (keep t b d i) (state t b i)
    (fun k z => alert t z (intended b i) d k) a
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (reference rows t (intended b i) d q n hd hn) (sq_nonneg _)))

theorem joint (hd : 42 ≤ d) (hn : n ≤ 1003) (hu : d ≤ 55) (g : ℕ) (a : ℝ) (ha : 0 < a) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain (g+1)))) ≤
      initialCost + (Merge.total rows t b d g + g * (a^2*bill d q n))/(2*a) := by
  refine (Merge.start rows t b hd hu).trans (add_le_add le_rfl ?_)
  rw [le_div_iff₀ (by positivity),mul_comm,Finset.mul_sum]
  have he := Finset.sum_le_sum (s := Finset.range g) (fun i _ => rate rows t b d q n hd hn i a)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at he
  exact he
end Circuit.Renewal
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
