module
public import FormalProof4FHE.TFHE.PBSNarrowCover
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Narrow
open Double Triple.Dormant Fiber Smooth
open Rectangle (alternating pair rect Code Choice reconstruct)
set_option exponentiation.threshold 60000

/-- Translate both smoothed neighbors by the first probe. Only the
difference to the second probe remains in the congruences. -/
def meets (u v : Space) (z : Poly) :=
  ∃ x x' : Space, (∀ i : Suffix, z (ix i) ≡ (x' i).val - ((x i).val:ℤ) [ZMOD 2^32]) ∧
    DoubleView.lifted (rect x x') (u-x) (v-x)

theorem keeps (u v : Space) (z z' : Poly) (he : ∀ j, z j ≡ z' j [ZMOD 2^32])
    (h : meets u v z) : meets u v z' := by
  obtain ⟨x,x',hx,hy⟩ := h
  exact ⟨x,x',fun i => (he _).symm.trans (hx i),hy⟩

theorem possible (u v : Space) (z : Poly) (w : Space) (h : meets u v z)
    (hw : ∀ i, ∃ δ : ℤ, |δ| ≤ 98 ∧ ((w i).val:ℤ) ≡ z (ix i) + δ [ZMOD 2^32]) :
    covered u v w := by
  obtain ⟨x,x',hx,y,y',d,e,ha,hb,hc⟩ := h
  have hu : u = x + (y+widen d) := by rw [hb];abel
  have hv : v = x + (y'+widen e) := by rw [hc];abel
  rw [hu,hv]
  apply cover _ _ _ _ _ d e ha
  intro i
  obtain ⟨δ,hδ,he⟩ := hw i
  exact ⟨δ,hδ,he.trans ((hx _).add_right _)⟩

end Circuit.Narrow
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
