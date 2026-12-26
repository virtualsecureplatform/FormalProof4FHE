module
public import FormalProof4FHE.TFHE.PBSNarrowQuality
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Narrow
open Double Triple.Dormant Fiber Smooth
open Exposure (Trace Supplies)
variable {ρ : Type} [Fintype ρ] (v : Exposure.Trace ρ) (a : ℕ)
def sourceAt :=
  ∃ (β : Type) (_ : Fintype β) (_ : Nonempty β) (F : Exposure.Cell → RingTape → β → Space),
    Exposure.Supplies v a F ∧ ∀ i, Quality (F i)


def prepared (s : Finset Op) :=
  ∀ p ∈ s, sourceAt v p.1 ∧ sourceAt v p.2

theorem weak (h : sourceAt v a) : Leaf.supplied v a := by
  obtain ⟨β,hf,hn,F,h,g⟩ := h
  refine ⟨β,hf,hn,F,h,fun i m b x T => ((g i).lists _ _ _ _).trans ?_⟩
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (Folded.positive _).le (by norm_num [AngleCount.discount])) (by norm_num)

theorem relax (s : Finset Op) (h : prepared v s) : Leaf.prepared v s :=
  fun p hp => ⟨weak v _ (h p hp).1,weak v _ (h p hp).2⟩

theorem inherit_set {s w : Finset Op} (h : prepared v s) (hw : w ⊆ s) : prepared v w :=
  fun e he => h e (hw he)

end Circuit.Narrow
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
