module
public import FormalProof4FHE.TFHE.PBSBackwardPrice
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

theorem chain42 (hc : balance rows t 42 ≤ 1/2^52) (g : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 42 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  all rows t b (by decide) (by decide) Margin.reference42 (by decide) hc g

theorem chain44 (hc : balance rows t 44 ≤ 1/2^52) (g : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 44 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  all rows t b (by decide) (by decide) Margin.reference44 (by decide) hc g

theorem chain46 (hc : balance rows t 46 ≤ 1/2^52) (g : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 46 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  all rows t b (by decide) (by decide) Margin.reference46 (by decide) hc g

theorem chain48 (hc : balance rows t 48 ≤ 1/2^52) (g : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 48 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  all rows t b (by decide) (by decide) Margin.reference48 (by decide) hc g

theorem chain55 (hc : balance rows t 55 ≤ 1/2^52) (g : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t 55 (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  all rows t b (by decide) (by decide) Margin.reference55 (by decide) hc g
end Circuit.Backward
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
