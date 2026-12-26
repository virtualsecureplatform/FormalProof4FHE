module
public import FormalProof4FHE.TFHE.PBSDoubleViewTable
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Relabel
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable {n : ℕ} (σ : Equiv.Perm (Fin (n+1)))
variable (s : Finset Op)

/-- Only the order used for the primary vertices in a counting
argument changes. Generated wires keep their original numbers. -/
def index (j : ℕ) := if h : j < n+1 then (σ ⟨j,h⟩).val else j

theorem primary {j : ℕ} (hj : j < n+1) : index σ j < n+1 := by
  rw [index,dite_eq_left hj]
  exact Fin.isLt _

theorem later {j : ℕ} (hj : n+1 ≤ j) : index σ j = j := by
  rw [index,dite_eq_right (not_lt.mpr hj)]

theorem before {i j : ℕ} (hj : n+1 ≤ j) (hi : i < j) : index σ i < j := by
  by_cases h : i < n+1
  · exact (primary σ h).trans_le hj
  rwa [later σ (not_lt.mp h)]

theorem inverse (i : ℕ) : index σ.symm (index σ i) = i := by
  by_cases hi : i < n+1
  · rw [index,dite_eq_left (primary σ hi)]
    simp [index,hi]
  simp only [later σ (not_lt.mp hi),later σ.symm (not_lt.mp hi)]

theorem injective : Function.Injective (index σ) := Function.LeftInverse.injective (inverse σ)

def edge (p : Op) := ordered (index σ p.1,index σ p.2)

def image := s.image (edge σ)

theorem orient (p : Op) : edge σ (ordered p) = edge σ p := by
  rw [ordered]
  split
  · exact Rooted.ordered_swap _ _
  rfl

theorem identity (p : Op) (hp : p.2 ≤ p.1) : edge σ.symm (edge σ p) = p := by
  unfold edge
  change edge σ.symm (ordered _) = _
  rw [orient]
  simp only [edge,inverse,Prod.mk.eta,ordered,ite_eq_right (not_lt.mpr hp)]

theorem inj (hs : orderedEdges s) : Set.InjOn (edge σ) s := by
  intro p hp q hq h
  exact (identity σ _ (hs p hp)).symm.trans
    ((congrArg (edge σ.symm) h).trans (identity σ _ (hs q hq)))

theorem size (hs : orderedEdges s) : (image σ s).card = s.card :=
  Finset.card_image_of_injOn (inj σ s hs)

theorem sorted : orderedEdges (image σ s) := by
  intro p hp
  obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hp
  unfold edge ordered
  split
  next h => exact h.le
  next h => exact not_lt.mp h

theorem top (p : Op) : (edge σ p).1 = max (index σ p.1) (index σ p.2) := by
  rw [edge,ordered]
  split
  next h => exact (max_eq_right h.le).symm
  next h => exact (max_eq_left (not_lt.mp h)).symm

theorem fixed (p : Op) (hp : p.2 ≤ p.1) (h : n+1 ≤ p.1) : (edge σ p).1 = p.1 := by
  rw [top,later _ h]
  rcases hp.eq_or_lt with he|hl
  · rw [he,later _ h,max_self]
  exact max_eq_left (before _ h hl).le

theorem limit (p : Op) (hp : p.2 ≤ p.1) (h : p.1 < n+1) :
    (edge σ p).1 < n+1 := by
  rw [top]
  exact max_lt (primary _ h) (primary _ (hp.trans_lt h))
end Circuit.Relabel
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
