module
public import FormalProof4FHE.TFHE.PBSScalarClip
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Scalar
open Triple.Dormant Response
open Merge (Key Frame state advanceState result good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
variable (d : ℕ) (k : Response.Fixed) (z : Frame)

local notation "κ" => attach k 0

theorem via42 (hc : Aperture.tests 51 (cost rows t 42)) (n : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 42 (chain (n+1)))) ≤
      (n+1:ℕ)*(1/2^40) :=
  by_phase rows t b 42 (by decide) (by decide) Compensated.reference42 (by decide) hc n

theorem via44 (hc : Aperture.tests 51 (cost rows t 44)) (n : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 44 (chain (n+1)))) ≤
      (n+1:ℕ)*(1/2^40) :=
  by_phase rows t b 44 (by decide) (by decide) Compensated.reference44 (by decide) hc n

theorem via46 (hc : Aperture.tests 51 (cost rows t 46)) (n : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 46 (chain (n+1)))) ≤
      (n+1:ℕ)*(1/2^40) :=
  by_phase rows t b 46 (by decide) (by decide) Compensated.reference46 (by decide) hc n

theorem via48 (hc : Aperture.tests 51 (cost rows t 48)) (n : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 48 (chain (n+1)))) ≤
      (n+1:ℕ)*(1/2^40) :=
  by_phase rows t b 48 (by decide) (by decide) Compensated.reference48 (by decide) hc n

theorem via55 (hc : Aperture.tests 51 (cost rows t 55)) (n : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 55 (chain (n+1)))) ≤
      (n+1:ℕ)*(1/2^40) :=
  by_phase rows t b 55 (by decide) (by decide) Compensated.reference55 (by decide) hc n
end Circuit.Scalar
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
