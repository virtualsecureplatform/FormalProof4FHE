module
public import FormalProof4FHE.TFHE.PBSVerifiedLogic
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Star
open Double Triple.Dormant Fiber Slide Cross
variable {n : ℕ} (s : Finset (Edge (n+1)))

/-- A single reference output is held fixed at vertex zero. A shift of
a primary by twice the stride toggles its edge to zero and leaves its
loop unchanged, including when both are selected. -/
theorem unary (a : Fin (n+1)) (ha : a ≠ 0) (he : (0,a) ∈ s)
    (hd : ∀ e ∈ s, e.1 = 0 ∨ e.1 = e.2) (r : Fin 7) (v : Column (n+1)) :
    relation s r v + relation s r (v + deltaAt a r + deltaAt a r) = 1 := by
  unfold relation
  rw [← Finset.sum_add_distrib,Finset.sum_eq_single_of_mem (0,a) he]
  · simp only [sampleBit,Cross.move,Ne.symm ha,↓reduceIte,sub_zero]
    rw [show valAt v (0,a) - stride r - stride r = valAt v (0,a) - 2*stride r by ring,Cross.flip]
  have hh : ∀ x : ZMod 2, x+x = 0 := by decide
  intro e h hn
  by_cases h₁ : e.1 = a
  · have h₂ : e.2 = a := ((hd e h).resolve_left (fun h₀ => ha (h₁.symm.trans h₀))).symm.trans h₁
    simp only [sampleBit,Cross.move,h₁,h₂,↓reduceIte]
    have h₃ : ∀ x y z : ZMod 2, x+y = 1 → y+z = 1 → x+z = 0 := by decide
    refine h₃ _ _ _ (Cross.flip _ _) ?_
    rw [show valAt v e - stride r - stride r - stride r - stride r =
      valAt v e - 2*stride r - 2*stride r by ring]
    exact Cross.flip _ _
  have h₂ : e.2 ≠ a := fun hu => hn (Prod.ext
    ((hd e h).resolve_right (fun ht => h₁ (ht.trans hu))) hu)
  rw [Cross.absent _ e a r h₁ h₂,Cross.absent _ e a r h₁ h₂]
  exact hh _
end Circuit.Star
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
