module
public import FormalProof4FHE.TFHE.PBSFiveChain
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Five
open Double Four Triple.Dormant

open Stride
variable (t : Twiddles) (bits : Fin 1 → Bool) (rows : RowLaws stock)

def later (d : ℕ) (v : Batch 1) :=
  ¬ initial t bits v ∧ ¬ blocked5 t bits v ∧ ∃ j < d,
    Stride.unpaid (secret v.1) t v.2.2 (Shared.Circuit.source bits)
      (Circuit.inputs bits v.1 v.2.1) (j+5)

theorem later_split (d : ℕ) (v : Batch 1)
    (h : outstanding t bits (d+1) v) : blocked5 t bits v ∨ later t bits d v := by
  obtain ⟨hn,j,hj,hu⟩ := h
  cases j with
  | zero => exact .inl (fifth_block t bits v ⟨hn,0,by decide,hu⟩)
  | succ j => exact or_iff_not_imp_left.mpr fun h => ⟨hn,h,j,by omega,hu⟩

theorem after_five (d : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Aggregate.failed48 t bits (chain (d+5)))) ≤
      (11651 + 4608*(d:ℝ))/2^54 + (stockLaw rows 1).real (Set.ofPred (later t bits d)) := by
  have hb : (stockLaw rows 1).real (Set.ofPred (outstanding t bits (d+1))) ≤
      1/2^43 + (stockLaw rows 1).real (Set.ofPred (later t bits d)) :=
    (measureReal_mono fun v h => later_split t bits d v h).trans
      ((measureReal_union_le _ _).trans (add_le_add_left (blocked5_bound t bits rows) _))
  refine (Stride.extension t bits rows (d+1)).trans ((add_le_add_right hb _).trans ?_)
  push_cast
  exact le_of_eq (by ring)

theorem sufficient_later (d : ℕ) (h : (stockLaw rows 1).real (Set.ofPred (later t bits d)) ≤
    (70269 + 11776*(d:ℝ))/2^54) :
    (stockLaw rows 1).real (Set.ofPred (Aggregate.failed48 t bits (chain (d+5)))) ≤
      (d+5:ℝ)/2^40 := by
  refine (after_five t bits rows d).trans ((add_le_add_right h _).trans ?_)
  exact le_of_eq (by ring)

end Circuit.Five
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
