module
public import FormalProof4FHE.TFHE.PBSCellShiftDensity
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.CellShift
open Double Triple.Dormant Fiber
open Smooth (Space)
variable {α : Type} [Fintype α] (F : RingTape → α → Space)
  (event : RingTape → α → Prop) (possible : RingTape → Space → Prop)

theorem transfer_at (R : RingTape)
    (h : ∀ a, event R a → ∀ d, possible R (F R a + spread d)) :
    (𝔼 a, flag (event R a)) ≤ 𝔼 y, density (F R) y * flag (possible R y) := by
  rw [density,Smooth.change,← Finset.univ_product_univ,Finset.expect_product]
  apply Finset.expect_le_expect
  intro a _
  apply Finset.le_expect Finset.univ_nonempty
  exact fun d _ => monoFlag fun hh => h a hh d
end Circuit.CellShift
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
