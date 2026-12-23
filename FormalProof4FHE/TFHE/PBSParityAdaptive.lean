module
public import FormalProof4FHE.TFHE.PBSParityLoss
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Parity
open Triple.Dormant Double Fiber
open Folded (price positive risk)
variable (s : Setup stock) (t : Twiddles) (r : RowWords) (f : RingTape → Hybrid.Registers)

/-- The starting registers can depend on the entire ring tape.
No distribution or accuracy hypothesis on them is needed. -/
theorem adaptive (os : List Op) (p o : Op) (h : readsLast o) :
    (𝔼 R, 𝔼 W, flag (lost s t (f R) os p o (R,W,r))) ≤ price (os.length + 1) := by
  refine (Finset.expect_le_expect fun R _ => pointwise s t (f R) os p o r h R).trans ?_
  rw [Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro W _
  exact Folded.mark_list s t r (decide (o.1 + o.2 = 0))
    (fun R => Fiber.side s t (f R) os o r W R)
    (fun R => labels s t (f R) os p r W R)
    (Folded.positive _).le (Folded.capacity _)
end Circuit.Parity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
