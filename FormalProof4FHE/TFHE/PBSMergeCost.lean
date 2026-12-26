module
public import FormalProof4FHE.TFHE.PBSMergeStart
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Merge
open Triple.Dormant
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool) (d : ℕ)
local notation "μ" => keys rows
local notation "ν" => inputLaw rows 1

def energy (i : ℕ) := moment μ ν (keep t b d i) (state t b i)
def added (i : ℕ) := gain μ ν (keep t b d (i+1)) (state t b i) (state t b (i+1))
def total (g : ℕ) := ∑ i ∈ Finset.range g, energy rows t b d i
def increase (g : ℕ) := ∑ i ∈ Finset.range g, ∑ j ∈ Finset.range i, added rows t b d j

theorem estimate (g : ℕ) :
    total rows t b d g ≤ g * (2786:ℝ) + increase rows t b d g := by
  have h := Finset.sum_le_sum (s := Finset.range g)
    (fun i _ => forecast t b rows _ (restrict t b d) i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
  exact h

theorem rate (hd : 42 ≤ d) (i : ℕ) (a : ℝ) :
    2*a * ((μ).prod ν).real (Set.ofPred (incident t b d i)) ≤
      energy rows t b d i + a^2 * bill d := by
  have h := comparison μ ν (keep t b d i) (state t b i)
    (fun k z => alert t z (intended b i) d k) a
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (reference_bound rows t (intended b i) hd) (sq_nonneg _)))

theorem joint (hd : 42 ≤ d) (hu : d ≤ 55) (g : ℕ) (a : ℝ) (ha : 0 < a) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain (g+1)))) ≤
      initialCost + (total rows t b d g + g * (a^2*bill d))/(2*a) := by
  refine (start rows t b hd hu).trans (add_le_add le_rfl ?_)
  rw [le_div_iff₀ (by positivity),mul_comm,Finset.mul_sum]
  have he := Finset.sum_le_sum (s := Finset.range g) (fun i _ => rate rows t b d hd i a)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at he
  exact he
end Circuit.Merge
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
