module
public import FormalProof4FHE.TFHE.PBSCompensatedRef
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
set_option exponentiation.threshold 18000
open Merge (Frame Key state)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1

theorem chain42 (g : ℕ) (hv : Overflow.value rows t b Renewal.horizon (2^172) ≤ 4934/2^41) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 42 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  Overflow.universal rows t b (by decide) (by decide) reference42 rfl g hv

theorem once42 (g : ℕ) (hp : Renewal.coincide rows t b Renewal.horizon ≤ 1/2^6797) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 42 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  chain42 rows t b g (Overflow.collision rows t b _ _ _ rfl hp)

theorem chain44 (g : ℕ) (hv : Overflow.value rows t b Renewal.horizon (2^166) ≤ 4934/2^41) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 44 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  Overflow.universal rows t b (by decide) (by decide) reference44 rfl g hv

theorem once44 (g : ℕ) (hp : Renewal.coincide rows t b Renewal.horizon ≤ 1/2^6803) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 44 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  chain44 rows t b g (Overflow.collision rows t b _ _ _ rfl hp)

theorem chain46 (g : ℕ) (hv : Overflow.value rows t b Renewal.horizon (2^147) ≤ 4934/2^41) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 46 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  Overflow.universal rows t b (by decide) (by decide) reference46 rfl g hv

theorem once46 (g : ℕ) (hp : Renewal.coincide rows t b Renewal.horizon ≤ 1/2^6822) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 46 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  chain46 rows t b g (Overflow.collision rows t b _ _ _ rfl hp)

theorem chain48 (g : ℕ) (hv : Overflow.value rows t b Renewal.horizon (2^130) ≤ 4934/2^41) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 48 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  Overflow.universal rows t b (by decide) (by decide) reference48 rfl g hv

theorem once48 (g : ℕ) (hp : Renewal.coincide rows t b Renewal.horizon ≤ 1/2^6839) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 48 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  chain48 rows t b g (Overflow.collision rows t b _ _ _ rfl hp)
end Circuit.Compensated
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
