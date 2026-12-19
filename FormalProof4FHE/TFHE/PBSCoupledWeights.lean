module
public import FormalProof4FHE.TFHE.PBSCoupledCheck
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Coupled
open Triple.Dormant Energy

set_option exponentiation.threshold 1200
set_option maxRecDepth 8000
set_option maxHeartbeats 6000000 in
theorem weights55 :
    Aggregate.checkWeight band1.limits 5 ∧ Aggregate.checkWeight band2.limits 9 ∧
    Aggregate.checkWeight band3.limits 14 ∧ Aggregate.checkWeight band4.limits 20 ∧
    Aggregate.checkWeight band5.limits 29 := by
  unfold Aggregate.checkWeight
  decide +kernel

end Coupled
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
