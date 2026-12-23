module
public import FormalProof4FHE.TFHE.PBSPairedJoint
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Paired
open Triple.Dormant Energy
set_option exponentiation.threshold 8192
open Merge (Key state intended)
variable (rows : RowLaws stock) (t : Twiddles) (b c : Fin 1 → Bool)
   (m n : ℕ) (d : ℕ)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
local notation "λ₀" => Measure.prod μ (Measure.prod ν ν)

/-- A collision measurement for each arm suffices. No joint
measurement for the two arms and no estimate conditioned on a fixed
key is required. -/
theorem terminal {a e q v : ℝ} (h : Renewal.covers d v q)
    (hp : pays d a e (3/2^42))
    (ha : a ≤ 2786 + q) (he : e ≤ 2786 + q)
    (hx : Fintype.card Merge.Frame * Renewal.coincide rows t b m ≤ a)
    (hy : Fintype.card Merge.Frame * Renewal.coincide rows t c n ≤ e) :
    (λ₀).real (Set.ofPred (failure t b c m n d)) ≤ (m+n+3:ℕ)*(1/2^40) := by
  refine (joint rows t b c m n d h.1 hp ?_ ?_
    (Renewal.from_terminal rows t b m h m (by omega) (hx.trans ha))
    (Renewal.from_terminal rows t c n h n (by omega) (hy.trans he))).trans ?_
  · refine le_trans ?_ hx
    exact mul_le_mul_of_nonneg_left (measureReal_mono fun _ w => w.2.2) (by positivity)
  · refine le_trans ?_ hy
    exact mul_le_mul_of_nonneg_left (measureReal_mono fun _ w => w.2.2) (by positivity)
  · push_cast
    linarith only [show (1:ℝ)/2^630 + 3/2^42 ≤ 1/2^40 by norm_num]
end Circuit.Paired
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
