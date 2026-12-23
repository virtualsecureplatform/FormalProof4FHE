module
public import FormalProof4FHE.TFHE.PBSVerifiedStock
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

/-- NAND(a,b), NAND(a,first), NAND(b,first), NAND(second,third).
As with Circuit.Op, indices count from the most recent output and
the instruction at the head executes last. -/
def diamond : List Op := [(1,0),(3,1),(1,0),(0,1)]

theorem forks_check : check 2 78 50 (Cone.distinct 2 Slide.forks) (2^39) := by
  decide +kernel

theorem forks64 (b : Fin 3 → Bool) :
    (stockLaw rows 3).real (Set.ofPred (Tilt.failure b t 64 Slide.forks)) ≤ 1/2^40 :=
  single b rows t (by decide) (by decide) Tilt.check64 _ forks_check

set_option maxRecDepth 4096 in
theorem complete_check : check 2 78 50 (Cone.distinct 2 Cross.complete) (2^39) := by
  decide +kernel

theorem complete64 (b : Fin 3 → Bool) :
    (stockLaw rows 3).real (Set.ofPred (Tilt.failure b t 64 Cross.complete)) ≤ 1/2^40 :=
  single b rows t (by decide) (by decide) Tilt.check64 _ complete_check
end Circuit.Verified
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
