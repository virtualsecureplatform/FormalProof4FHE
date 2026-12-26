module
public import FormalProof4FHE.TFHE.PBSGroupedTurn
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Grouped
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable {ρ α : Type} [Fintype ρ] [Fintype α] [Nonempty α]
   (v : Exposure.Trace ρ) (F : RingTape → α → Space)
  (a : ℕ) (s : Finset Op)

theorem prepared (hf : Light F) (hv : ready v s) :
    ready (front v F) (s.image (turn a)) := by
  intro q hq
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨hu,hw⟩ := hv p hp
  unfold turn
  split
  next =>
    refine ⟨?_,head v F hf⟩
    change Available (front v F) (if p.2 = a then 0 else p.2+1)
    split
    · exact head v F hf
    exact shift v F _ hw
  exact ⟨shift v F _ hu,shift v F _ hw⟩
end Circuit.Grouped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
