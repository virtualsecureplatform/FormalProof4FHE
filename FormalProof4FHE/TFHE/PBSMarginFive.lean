module
public import FormalProof4FHE.TFHE.PBSMarginChains
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Margin
open Triple.Dormant Energy
open Circuit.Dyadic (Rate tilt maskUnit bodyUnit bodyCost mask_pos body_positive price)
open Spectral (powerOf)
set_option exponentiation.threshold 2048
open Merge (Key Frame state intended)
variable (rows : RowLaws stock) (t : Twiddles) (b c : Fin 1 → Bool)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
local notation "λ₀" => Measure.prod μ (Measure.prod ν ν)

theorem five42 :
    (λ₀).real (Set.ofPred (Paired.failure t b c 1 1 42)) ≤ 1/2^60 :=
  (Clipped.five rows t b c (by decide) (by decide) reference42
    (by positivity : (0:ℝ) < 2^74)).trans (by norm_num [Clipped.reserve])

theorem five44 :
    (λ₀).real (Set.ofPred (Paired.failure t b c 1 1 44)) ≤ 1/2^56 :=
  (Clipped.five rows t b c (by decide) (by decide) reference44
    (by positivity : (0:ℝ) < 2^69)).trans (by norm_num [Clipped.reserve])

theorem five46 :
    (λ₀).real (Set.ofPred (Paired.failure t b c 1 1 46)) ≤ 1/2^50 :=
  (Clipped.five rows t b c (by decide) (by decide) reference46
    (by positivity : (0:ℝ) < 2^63)).trans (by norm_num [Clipped.reserve])

theorem five48 :
    (λ₀).real (Set.ofPred (Paired.failure t b c 1 1 48)) ≤ 1/2^44 :=
  (Clipped.five rows t b c (by decide) (by decide) reference48
    (by positivity : (0:ℝ) < 2^57)).trans (by norm_num [Clipped.reserve])
end Circuit.Margin
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
