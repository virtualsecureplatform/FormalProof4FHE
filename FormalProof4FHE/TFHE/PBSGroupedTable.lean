module
public import FormalProof4FHE.TFHE.PBSGroupedSquare
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Grouped
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable (s : Finset Op) (a : ℕ)

def targets (f : ℕ → Space) : Finset Marks :=
  s.powerset.image (fun u => -edgesum u f)

theorem size (f : ℕ → Space) :
    ((targets s f).card:ℝ) ≤ 2^s.card := by
  exact_mod_cast Finset.card_image_le.trans_eq (Finset.card_powerset s)

theorem same (hs : orderedEdges s) (hl : ∀ e ∈ s, e.1 < a)
    (f g : ℕ → Space) (he : ∀ j < a, f j = g j) :
    targets s f = targets s g := by
  refine Finset.image_congr ?_
  intro u hu
  have h := Finset.mem_powerset.mp hu
  exact congrArg Neg.neg (congruent u a (fun e he => hs e (h he))
    (fun e he => hl e (h he)) f g he)

theorem marked (u w : Finset Op) (hw : w ⊆ s) (hd : Disjoint u w)
    (f : ℕ → Space) (h : edgesum (u ∪ w) f = 0) :
    edgesum u f ∈ targets s f := by
  unfold edgesum at h
  rw [Finset.sum_union hd] at h
  exact Finset.mem_image.mpr ⟨w,Finset.mem_powerset.mpr hw,(eq_neg_of_add_eq_zero_left h).symm⟩
end Circuit.Grouped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
