module
public import FormalProof4FHE.TFHE.PBSRippleBlock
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
open Response (unpaid accumulated future localCost)
open Aperture (controls)

theorem phase (hd : 42 ≤ d) (hu : d ≤ 55) {e : ℕ}
    (h : Mixed.witness d e) (he : 64 ≤ e)
    (hc : tests (Scalar.cost rows t d)) (n : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain (n+1)))) ≤
      (n+1:ℕ)*(1/2^40) :=
  via rows t b hd hu h he (Scalar.controls rows t b d hd) hc n

theorem via42 (hc : tests (Scalar.cost rows t 42)) (n : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 42 (chain (n+1)))) ≤
      (n+1:ℕ)*(1/2^40) :=
  phase rows t b (by decide) (by decide) Compensated.reference42 (by decide) hc n

theorem via44 (hc : tests (Scalar.cost rows t 44)) (n : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 44 (chain (n+1)))) ≤
      (n+1:ℕ)*(1/2^40) :=
  phase rows t b (by decide) (by decide) Compensated.reference44 (by decide) hc n

theorem via46 (hc : tests (Scalar.cost rows t 46)) (n : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 46 (chain (n+1)))) ≤
      (n+1:ℕ)*(1/2^40) :=
  phase rows t b (by decide) (by decide) Compensated.reference46 (by decide) hc n

theorem via48 (hc : tests (Scalar.cost rows t 48)) (n : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 48 (chain (n+1)))) ≤
      (n+1:ℕ)*(1/2^40) :=
  phase rows t b (by decide) (by decide) Compensated.reference48 (by decide) hc n

theorem via55 (hc : tests (Scalar.cost rows t 55)) (n : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 55 (chain (n+1)))) ≤
      (n+1:ℕ)*(1/2^40) :=
  phase rows t b (by decide) (by decide) Compensated.reference55 (by decide) hc n
end Circuit.Ripple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
