module
public import FormalProof4FHE.TFHE.PBSMixedCountBoard
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.MixedCount
open Double Triple.Dormant Transcript Harmonic
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 200000

theorem first : ∀ x y : C, get 1 x y = if (x,y) = (0,0) then 1 else 0 := by
  decide +kernel

theorem down : valid (-1) 1 11 := by
  unfold valid agrees
  decide +kernel

theorem up4 : valid 1 (run (-1) 1 4) 4 := by
  unfold valid agrees
  decide +kernel

theorem up8 : valid 1 (run (-1) 1 8) 8 := by
  unfold valid agrees
  decide +kernel

theorem up11 : valid 1 (run (-1) 1 11) 11 := by
  unfold valid agrees
  decide +kernel
end Circuit.MixedCount
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
