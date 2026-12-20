module
public import FormalProof4FHE.TFHE.PBSPolarSource
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Polar
open Triple.Dormant
open Merge (Key Frame advanceState)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool) {d : ℕ}
local notation "μ" => Merge.keys rows
set_option exponentiation.threshold 8192
set_option maxRecDepth 24000

theorem every (hd : 42 ≤ d) (hu : d ≤ 55)
    (hc : Beyond.rest rows t d 5000 ≤ 1/(311*2^40) - 29/2^68) (g : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) := by
  refine Beyond.scaled rows t b hd hu (D:=311) (by norm_num) ?_ ?_ g
  · intro n
    exact (actual rows t b hd hu n).trans
      (add_le_add (by norm_num [Beyond.entry,Overflow.entry]) le_rfl)
  linarith only [hc]
end Circuit.Polar
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
