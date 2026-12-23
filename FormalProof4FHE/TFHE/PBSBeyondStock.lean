module
public import FormalProof4FHE.TFHE.PBSBeyondTail
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Beyond
open Triple.Dormant Backward
open Merge (Key Frame advanceState)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool) {d : ℕ}
local notation "μ" => Merge.keys rows
set_option exponentiation.threshold 8192
set_option maxRecDepth 24000

/-- Signed count from which states reaching a first failure
within m steps have been removed. -/
def rest (d m : ℕ) :=
  remainder μ (advanceState t) (Backward.bad t d) (Backward.allowed t d) m (2^40)

theorem trimmed (hd : 42 ≤ d) (hu : d ≤ 55) {m : ℕ} (hm : m+1 ≤ 5517) :
    risk rows t d ≤ 29 * (Revisit.early (m+1):ℝ) + rest rows t d m := by
  refine (remove μ (advanceState t) (Backward.bad t d) (Backward.allowed t d)
    m (2^40)).trans ?_
  exact add_le_add (mul_le_mul (Lifetime.harmonic_limit le_rfl)
    (Revisit.through rows t hd hu le_rfl hm) (mass_nonneg _ _) (by norm_num)) le_rfl

theorem five_thousand (hd : 42 ≤ d) (hu : d ≤ 55) :
    risk rows t d ≤ 29/2^68 + rest rows t d 5000 := by
  refine (trimmed rows t hd hu (by decide : 5000+1 ≤ 5517)).trans (add_le_add ?_ le_rfl)
  have h := Rat.cast_le (K := ℝ) |>.mpr (show Revisit.early (5000+1) ≤ 1/2^68 by decide +kernel)
  push_cast at h
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 29)).trans ?_
  norm_num

theorem scaled (hd : 42 ≤ d) (hu : d ≤ 55) {D : ℝ} (hp : 0 ≤ D)
    (he : ∀ g : ℕ, (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain (g+1)))) ≤
      Overflow.entry + D * mass μ (danger t d g))
    (hc : D * (29/2^68 + rest rows t d 5000) ≤ 1/2^40) (g : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) := by
  by_cases hs : 2^40 ≤ g+1
  · exact Renewal.saturation rows t b g hs
  have hr := (controls μ (advanceState t) (Backward.bad t d) (Backward.allowed t d)
    g (2^40) (by omega)).trans
      (mul_le_mul_of_nonneg_left (five_thousand rows t hd hu) (by positivity))
  refine (he g).trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hr hp)).trans ?_)
  rw [Nat.cast_succ,add_mul,one_mul,add_comm (_ * (1/2^40):ℝ),mul_left_comm]
  exact add_le_add (by norm_num [Overflow.entry]) (mul_le_mul_of_nonneg_left hc (by positivity))

theorem every (hd : 42 ≤ d) (hu : d ≤ 55)
    (hc : rest rows t d 5000 ≤ 1/(2786*2^40) - 29/2^68) (g : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) := by
  refine scaled rows t b hd hu (by norm_num) (Backward.initial rows t b hd hu) ?_ g
  linarith only [hc]
end Circuit.Beyond
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
