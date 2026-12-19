module
public import FormalProof4FHE.TFHE.PBSGroupedFront
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Grouped
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable (a : ℕ) (p : Op) (s : Finset Op)

/-- The chosen vertex is numbered zero in the comparison trace.
The larger endpoint comes first, even on reversed edges. -/
def turn : Op :=
  if p.1 = a then (if p.2 = a then 0 else p.2+1,0) else (p.1+1,p.2+1)

theorem injective : Function.Injective (turn a) := by
  rintro ⟨x,y⟩ ⟨u,v⟩
  simp only [turn,Prod.mk.injEq]
  split_ifs <;> simp only [Prod.mk.injEq] <;> omega

theorem ordered (hs : orderedEdges s) : orderedEdges (s.image (turn a)) := by
  intro q hq
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
  have hl := hs p hp
  unfold turn
  split <;> simp [hl]

theorem read (hs : p.2 ≤ p.1) (hl : p.1 ≤ a)
    (f g : ℕ → Space) (he : ∀ j < a, f j = g (j+1)) (hx : f a = g 0) :
    label (f p.1) (f p.2) = label (g (turn a p).1) (g (turn a p).2) := by
  unfold turn
  split
  next h =>
    rw [h,hx]
    by_cases hb : p.2 = a
    · simp [hb,hx]
    simp only [ite_eq_right hb,he p.2 (by omega)]
    exact label_comm _ _
  next h => simp only [he p.1 (by omega),he p.2 (by omega)]

theorem renamed (hs : orderedEdges s) (hl : lastAt s a)
    (f g : ℕ → Space) (he : ∀ j < a, f j = g (j+1)) (hx : f a = g 0) :
    edgesum (s.image (turn a)) g = edgesum s f := by
  rw [edgesum,Finset.sum_image (injective a).injOn]
  exact Finset.sum_congr rfl fun p hp => (read a p (hs p hp) (hl p hp) f g he hx).symm
end Circuit.Grouped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
