module
public import FormalProof4FHE.TFHE.PBSVerifiedExamples
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Verified
open Double Triple.Dormant Fiber Slide

open Circuit.Radius (missed base)
open Branch (atGate measured gap novel split_gate priced)
set_option exponentiation.threshold 8192
variable {n d k c a : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem diamond_logic (b : Fin 2 → Bool) : logic (Shared.Circuit.source b) diamond 0 =
    Bool.xor (b 0) (b 1) := by
  let N := Gate.nand.truth
  change N (N (b 0) (N (b 0) (b 1))) (N (b 1) (N (b 0) (b 1))) = _
  cases b 0 <;> cases b 1 <;> rfl

theorem needs_diamond :
    ¬ accepts 1 (Cone.distinct 1 diamond) := by decide +kernel

/-- A=N(a,a), B=N(A,A), C=N(A,a), D=N(B,C). -/
def reunion : List Op := [(0,1),(1,2),(0,0),(0,0)]

theorem needs_more :
    4096 ≤ cost66 0 (Cone.distinct 0 reunion).tail (0,1) ∧
    ¬ accepts 0 (Cone.distinct 0 reunion) := by decide +kernel
end Circuit.Verified
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
