module
public import FormalProof4FHE.TFHE.PBSBackwardTrim
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Backward
open Triple.Dormant
open Merge (Key Frame state advanceState intended good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool) {d e : ℕ}
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1

/-- Contributions of states already failing the next NAND have been
removed, as have all states that can never reach such a failure. -/
def late (d : ℕ) :=
  remainder μ (advanceState t) (bad t d) (allowed t d) (2^40)

theorem shifted (hd : 42 ≤ d) (h : Mixed.witness d e) {u : ℝ} (hu : level rows t d 1 ≤ u) :
    risk rows t d ≤ 41 * (2 * (1/2^e) + u) + late rows t d := by
  refine (trimmed μ (advanceState t) (bad t d) (allowed t d) _).trans
    (add_le_add ?_ le_rfl)
  exact mul_le_mul ((logarithmic 40).trans (by norm_num)) (add_le_add (one rows t hd h) hu)
    (add_nonneg (mass_nonneg _ _) (mass_nonneg _ _)) (by norm_num)

set_option exponentiation.threshold 1024 in
theorem budget (hd : 42 ≤ d) (hu : d ≤ 55)
    (hp : risk rows t d ≤ 23/2^56) (g : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) := by
  by_cases hs : 2^40 ≤ g+1
  · exact Renewal.saturation rows t b g hs
  refine (initial rows t b hd hu g).trans
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((controls μ (advanceState t) (bad t d) (allowed t d) g (2^40) (by omega)).trans
      (mul_le_mul_of_nonneg_left hp (by positivity))) (by norm_num))).trans ?_)
  rw [Nat.cast_succ,add_mul,one_mul,add_comm (_ * (1/2^40):ℝ),mul_left_comm]
  exact add_le_add (by norm_num [Overflow.entry]) (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))
end Circuit.Backward
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
