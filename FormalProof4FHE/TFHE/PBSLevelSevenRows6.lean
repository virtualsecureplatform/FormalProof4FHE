module
public import FormalProof4FHE.TFHE.PBSLevelSevenBoard
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.LevelSeven
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 40000000

theorem rows_ok_6 : checkRows 34 10 = true := by decide +kernel
end Circuit.LevelSeven
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
