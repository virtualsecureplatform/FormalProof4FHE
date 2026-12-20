module
public import FormalProof4FHE.TFHE.PBSSparseRange
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Sparse
open Double Triple.Dormant Transcript
variable {n : ℕ} (rows : RowLaws stock) (bits : Fin (n+1) → Bool) (t : Twiddles)
variable (bs : List Op) (b m h : ℕ)
set_option exponentiation.threshold 18000

variable (os : List Op)
local notation "P" => Measure.real (stockLaw rows (n+1)) (Set.ofPred (Tilt.failure bits t 72 os))

def fits := heavy rows bits t (cutoff os.length) os ≤ os.length * (1/2^41)

theorem stock72 (hl : Fiber.linked os) (hn : os.length ≤ 2^40) (ha : fits rows bits t os) :
    P ≤ os.length * (1/2^40) := by
  refine (bound rows bits t os hl hn).trans ((add_le_add ha le_rfl).trans_eq ?_)
  ring

theorem certified (d : ℕ) (hd : 42 ≤ d) (hu : d ≤ 72)
    (hl : Fiber.linked os) (hn : os.length ≤ 2^40) (ha : fits rows bits t os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      os.length * (1/2^40) :=
  (measureReal_mono (Margin.shrink bits t hd hu os)).trans (stock72 rows bits t os hl hn ha)
end Circuit.Sparse
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
