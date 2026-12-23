module
public import FormalProof4FHE.TFHE.PBSGroupedReady
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Grouped
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable {ρ α : Type} (v : Exposure.Trace ρ) (F : RingTape → α → Space)
  (a : ℕ) (s : Finset Op)

def possible (f : ℕ → Space) (x : Space) :=
  ∃ u ⊆ s, u.Nonempty ∧ applied u a f x = 0

theorem witness (hs : orderedEdges s) (hl : lastAt s a)
    (R : RingTape) (z : ρ) (t : α) (ho : v.ok R z a)
    (h : possible a s (v.get R z) (F R t)) :
    event (front v F) (s.image (turn a)) R (t,z) := by
  obtain ⟨u,hu,hn,he⟩ := h
  refine ⟨?_,u.image (turn a),Finset.image_mono _ hu,hn.image (turn a),?_⟩
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    have hh := hs p hp
    have ht := hl p hp
    unfold turn
    split
    · change (front v F).ok R (t,z) (if p.2 = a then 0 else p.2+1)
      split
      · trivial
      next h => exact v.earlier R z a p.2 (by omega) ho
    next h => exact v.earlier R z a p.1 (by omega) ho
  refine (renamed a u (fun e h => hs e (hu h)) (fun e h => hl e (hu h))
    (replaceAt a (v.get R z) (F R t)) _ ?_ ?_).trans he
  · intro j hj
    simp only [replaceAt,ite_eq_right hj.ne]
    rfl
  simp [replaceAt,front]
end Circuit.Grouped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
