module
public import FormalProof4FHE.TFHE.PBSParityBudget
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Parity
open Triple.Dormant Double Fiber
set_option exponentiation.threshold 8192
set_option maxRecDepth 16000

theorem fits42 : fits 4379 190 193 := by decide +kernel

theorem fits44 : fits 4409 184 195 := by decide +kernel

theorem fits46 : fits 4501 165 176 := by decide +kernel

theorem fits48 : fits 4583 148 159 := by decide +kernel

theorem fits55 : fits 4804 102 114 := by decide +kernel

theorem fits69 : fits 5060 49 61 := by decide +kernel

theorem fits72 : fits 5093 42 53 := by decide +kernel
end Circuit.Parity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
