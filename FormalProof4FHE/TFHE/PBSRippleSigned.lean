module
public import FormalProof4FHE.TFHE.PBSRippleHigh
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Ripple
open Double Triple.Dormant Fiber Priority Cascade
open Merge (Frame Key advanceState)
open Backward (danger)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool) {d : ℕ}
local notation "μ" => Merge.keys rows
set_option exponentiation.threshold 8192

theorem trimmed (hd : 42 ≤ d) (hu : d ≤ 55) :
    Backward.risk rows t d ≤ 29/2^68 + Beyond.rest rows t d 5226 := by
  refine (Beyond.remove μ (advanceState t) (Backward.bad t d) (Backward.allowed t d)
    5226 (2^40)).trans (add_le_add ?_ le_rfl)
  refine (mul_le_mul (Lifetime.harmonic_limit le_rfl)
    (through5227 rows t hd hu (by decide : 5226+1 ≤ 5227))
    (Backward.mass_nonneg _ _) (by norm_num)).trans_eq ?_
  norm_num

theorem every (hd : 42 ≤ d) (hu : d ≤ 55)
    (hc : Beyond.rest rows t d 5226 ≤ 1/(311*2^40) - 29/2^68) (g : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) := by
  by_cases hs : 2^40 ≤ g+1
  · exact Renewal.saturation rows t b g hs
  have hr := (Backward.controls μ (advanceState t) (Backward.bad t d) (Backward.allowed t d)
    g (2^40) (by omega)).trans
      (mul_le_mul_of_nonneg_left (trimmed rows t hd hu) (by positivity))
  refine (Polar.actual rows t b hd hu g).trans
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 311))).trans ?_)
  rw [Nat.cast_succ,add_mul,one_mul,add_comm (_ * (1/2^40):ℝ),mul_left_comm]
  exact add_le_add (by norm_num [Beyond.entry])
    (mul_le_mul_of_nonneg_left (by linarith only [hc]) (by positivity))
end Circuit.Ripple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
