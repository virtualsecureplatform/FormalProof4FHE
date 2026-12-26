module
public import FormalProof4FHE.TFHE.PBSQuarterProbability
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Quarter
open Double Triple.Dormant Transcript Harmonic
variable {n : ℕ} (rows : RowLaws stock) (bits : Fin (n+1) → Bool) (t : Twiddles)
variable (b m h : ℕ) (os : List Op)
open Sparse (issued risk small later earlier)
set_option exponentiation.threshold 18000

local notation "G" => List.length os
local notation "P" => Measure.real (stockLaw rows (n+1)) (Set.ofPred (Tilt.failure bits t 72 os))

theorem check (d : ℕ) (hd : 42 ≤ d) (hu : d ≤ 72)
    (hl : Fiber.linked os) (hn : G ≤ 5517)
    (ha : residualRisk rows bits t os ≤ G * (1/2^41)) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      G * (1/2^40) := by
  refine (measureReal_mono (Margin.shrink bits t hd hu os)).trans
    ((probability rows bits t os hl hn).trans ((add_le_add ha le_rfl).trans_eq ?_))
  ring
end Circuit.Quarter
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
