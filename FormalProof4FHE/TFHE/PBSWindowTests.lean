module
public import FormalProof4FHE.TFHE.PBSWindowSufficient
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Window
open Triple.Dormant
set_option exponentiation.threshold 1024
open Merge (Key Frame state advanceState intended good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool) {d : ℕ}
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
local notation "λ₀" => Measure.prod μ ν

theorem long (hd : 42 ≤ d) (hu : d ≤ 69)
    (hc : covers rows t b d 5116 16 256 4814) (g : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  sufficient rows t b hd hu (u := 15/16) (by decide) (by decide) (by decide) (by norm_num)
    ((below rows t b hd _).trans
      ((early rows t b hd hu le_rfl).trans (by norm_num))) (by norm_num) (by norm_num) hc g

theorem medium (hd : 42 ≤ d) (hu : d ≤ 69)
    (hc : covers rows t b d 256 16 256 240) (g : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  sufficient rows t b hd hu (u := 1/8192) (by decide) (by decide) (by decide) (by norm_num)
    ((below rows t b hd _).trans ((front rows t b hd hu (by decide)).trans
      (by norm_num))) (by norm_num) (by norm_num) hc g

theorem short (hd : 42 ≤ d) (hu : d ≤ 69)
    (hc : covers rows t b d 64 64 64 63) (g : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) :=
  sufficient rows t b hd hu (u := 1/8192) (by decide) (by decide) (by decide) (by norm_num)
    ((below rows t b hd _).trans ((front rows t b hd hu (by decide)).trans
      (by norm_num))) (by norm_num) (by norm_num) hc g
end Circuit.Window
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
