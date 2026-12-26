module
public import FormalProof4FHE.TFHE.PBSEighthRisk
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Eighth
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Quarter (low gain scale)
variable {n : ℕ}
set_option exponentiation.threshold 18000

variable (rows : RowLaws stock) (bits : Fin (n+1) → Bool) (t : Twiddles) (os : List Op)
local notation "G" => List.length os
local notation "op" => ((0,0) : Op)
local notation "P" => Measure.real (stockLaw rows (n+1)) (Set.ofPred (Tilt.failure bits t 72 os))

def fits (g : ℕ) := risk rows bits t (chain g) ≤ g * (1/2^41)

theorem stock72 (g : ℕ) (hn : g ≤ 5517) (ha : fits rows bits t g) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t 72 (chain g))) ≤
      g * (1/2^40) := by
  refine (probability rows bits t g hn).trans ((add_le_add ha le_rfl).trans_eq ?_)
  ring

theorem certified (d : ℕ) (hd : 42 ≤ d) (hu : d ≤ 72)
    (g : ℕ) (hn : g ≤ 5517) (ha : fits rows bits t g) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d (chain g))) ≤
      g * (1/2^40) :=
  (measureReal_mono (Margin.shrink bits t hd hu (chain g))).trans
    (stock72 rows bits t g hn ha)
end Circuit.Eighth
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
