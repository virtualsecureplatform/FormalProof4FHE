module
public import FormalProof4FHE.TFHE.PBSCompensatedChains
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Compensated
open Triple.Dormant Energy
open Circuit.Dyadic (Rate tilt maskUnit bodyUnit bodyCost mask_pos body_positive price)
open Spectral (powerOf)
open Margin (size weight)
set_option exponentiation.threshold 2048
open Merge (Key Frame state intended)
variable (rows : RowLaws stock) (t : Twiddles) (b c : Fin 1 → Bool)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
local notation "λ₀" => Measure.prod μ (Measure.prod ν ν)

theorem five42 :
    (λ₀).real (Set.ofPred (Paired.failure t b c 1 1 42)) ≤ 1/2^61 :=
  (Clipped.five rows t b c (by decide) (by decide) reference42
    (by positivity : (0:ℝ) < 2^71*13)).trans (by norm_num [Clipped.reserve])

theorem five44 :
    (λ₀).real (Set.ofPred (Paired.failure t b c 1 1 44)) ≤ 1/2^59 :=
  (Clipped.five rows t b c (by decide) (by decide) reference44
    (by positivity : (0:ℝ) < 2^73)).trans (by norm_num [Clipped.reserve])

theorem five46 :
    (λ₀).real (Set.ofPred (Paired.failure t b c 1 1 46)) ≤ 1/2^53 :=
  (Clipped.five rows t b c (by decide) (by decide) reference46
    (by positivity : (0:ℝ) < 2^66)).trans (by norm_num [Clipped.reserve])

theorem five48 :
    (λ₀).real (Set.ofPred (Paired.failure t b c 1 1 48)) ≤ 1/2^48 :=
  (Clipped.five rows t b c (by decide) (by decide) reference48
    (by positivity : (0:ℝ) < 2^57*13)).trans (by norm_num [Clipped.reserve])
end Circuit.Compensated
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
