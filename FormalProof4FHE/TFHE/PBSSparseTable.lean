module
public import FormalProof4FHE.TFHE.PBSSparseCount
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Sparse
open Double Triple.Dormant Transcript
variable {n : ℕ} (j : Fin n)
set_option exponentiation.threshold 18000
set_option maxRecDepth 16000

theorem short (hn : n ≤ 5517) : (earlier j 550).card ≤ 2^2580 :=
  count j 549 2580 hn 9 (by norm_num) (by decide +kernel)

theorem medium (hn : n ≤ 8019) : (earlier j 470).card ≤ 2^2580 :=
  count j 469 2580 hn 15 (by norm_num) (by decide +kernel)
end Circuit.Sparse
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
