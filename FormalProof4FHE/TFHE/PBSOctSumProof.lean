module
public import FormalProof4FHE.TFHE.PBSOctSumTable
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.OctSum
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Five (Oct)
open Letters (ways oct)
set_option exponentiation.threshold 24000

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem first : ∀ x y : Oct, get 0 x y = ways 0 x y := by decide +kernel

theorem steps : ∀ m : Fin 15, agrees m.val := by
  unfold agrees
  decide +kernel

theorem checked : ∀ x y : Oct, get 15 x y ≤ 35770280 := by decide +kernel
end Circuit.OctSum
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
