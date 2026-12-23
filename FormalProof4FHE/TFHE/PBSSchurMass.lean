module
public import FormalProof4FHE.TFHE.PBSSchurBound
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Schur
open Double Triple.Dormant Fiber Smooth Rectangle
variable {α β : Type} [Fintype α] [Fintype β] (f : α → Space) (g : β → Space)

abbrev Points (α β : Type) := (α × Offset) × (β × Offset)

def atPoint (z w : Points α β) :=
  rect (f z.1.1) (f w.1.1) (g z.2.1) (g w.2.1)

theorem integral :
    mass f g = 𝔼 z, 𝔼 w, flag (atPoint f g z w) := by
  simp only [pair_avg,atPoint,Fintype.expect_const]
  unfold Rectangle.mass
  exact Finset.expect_congr rfl fun x _ => Finset.expect_comm _ _ _

set_option exponentiation.threshold 6000 in
theorem sharp :
    mass f g ≤ norm2 f * norm2 g * (1/2^2646) := by
  rw [integral,mul_comm]
  let H := fun z : Points α β => potential (f z.1.1) (g z.2.1)
  let B := fun z : Points α β => row (f z.1.1) (g z.2.1)
  let G := Prod.map (blur f) (blur g)
  have ha := bound G H (fun _ => weight_pos _ _) (atPoint f g)
    (fun _ _ => opposite _ _ _ _) B (fun _ _ => row_nonneg _ _ _)
    (fun _ _ h => witness _ _ _ _ h _ _) _ (fun _ => row_sum _ _)
  rw [show G = Prod.map (blur f) (blur g) by rfl,pair_moment] at ha
  exact ha

end Circuit.Schur
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
