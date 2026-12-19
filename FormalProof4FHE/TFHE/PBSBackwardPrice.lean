module
public import FormalProof4FHE.TFHE.PBSBackwardEntry
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Backward
open Triple.Dormant
set_option exponentiation.threshold 1024
open Merge (Key Frame state advanceState intended good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool) {d e : ℕ}
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1

/-- One signed count for every nontrivial length combined. -/
def balance (d : ℕ) :=
  correction μ (advanceState t) (bad t d) (allowed t d) (2^40)

def risk (d : ℕ) :=
  cost μ (advanceState t) (bad t d) (allowed t d) (2^40)

theorem price (hd : 42 ≤ d) (h : Mixed.witness d e) :
    risk rows t d ≤ 82 * (1/2^e) + balance rows t d := by
  rw [risk,identity]
  refine add_le_add ?_ le_rfl
  have he : harmonic (2^40) ≤ 41 := (logarithmic 40).trans (by norm_num)
  refine (mul_le_mul he (one rows t hd h) (mass_nonneg _ _) (by norm_num)).trans_eq ?_
  ring

theorem joint (hd : 42 ≤ d) (hu : d ≤ 55) (h : Mixed.witness d e)
    (g : ℕ) (hg : g ≤ 2^40) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain (g+1)))) ≤
      Overflow.entry + 2786 * (g * (82 * (1/2^e) + balance rows t d)) := by
  refine (initial rows t b hd hu g).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  refine (controls μ (advanceState t) (bad t d) (allowed t d) _ _ hg).trans ?_
  exact mul_le_mul_of_nonneg_left (price rows t hd h) (by positivity)

theorem all (hd : 42 ≤ d) (hu : d ≤ 55) (h : Mixed.witness d e)
    (he : 64 ≤ e) (hc : balance rows t d ≤ 1/2^52) (g : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) := by
  by_cases hs : 2^40 ≤ g+1
  · exact Renewal.saturation rows t b g hs
  have ht : 82*((1:ℝ)/2^e) + balance rows t d ≤ 82*(1/2^64) + 1/2^52 := by
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hc
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he)
  refine (joint rows t b hd hu h g (by omega)).trans
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ht (by positivity)) (by norm_num))).trans ?_)
  rw [Nat.cast_succ]
  rw [add_mul,one_mul,add_comm (_ * (1/2^40):ℝ),mul_left_comm]
  exact add_le_add (by norm_num [Overflow.entry]) (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))
end Circuit.Backward
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
