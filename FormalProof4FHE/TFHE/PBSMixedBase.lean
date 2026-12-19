module
public import FormalProof4FHE.TFHE.PBSMixedStep
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mixed
open Triple.Dormant Circuit.Interior
open Merge (Frame)
variable (rows : RowLaws stock) (t : Twiddles) (z w : Frame) (i j : Bool) (d : ℕ)
  (q : Dyadic.Rate) (n : ℕ)
local notation "μ" => Merge.keys rows

theorem base (hn : n ≤ 222) :
    (μ).real (Set.ofPred (Renewal.missed t z w i j d)) ≤
      1/2^896 + risk rows t z w i j 42 + RMS.bill q n d := by
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add (heavy rows) le_rfl))
      (rotation rows t z w i j d q n hn)))
  intro a h
  by_cases hg : light a
  · rcases separation t z w i j d a h hg with e|e
    · exact Or.inl (Or.inr ⟨hg,e⟩)
    exact Or.inr e
  exact Or.inl (Or.inl (not_not.mp hg))

theorem pair (hn : n ≤ 222) :
    (μ).real (Set.ofPred (Renewal.missed t z w i j d)) ≤ 1/2^236 + RMS.bill q n d := by
  have h := (Rat.cast_le (K := ℝ)).mpr charge.1
  push_cast at h
  exact (base rows t z w i j d q n hn).trans
    (add_le_add ((add_le_add le_rfl (layers rows t z w i j ready).1).trans h) le_rfl)

theorem diagonal (hn : n ≤ 222) :
    (μ).real (Set.ofPred (Renewal.missed t z z i i d)) ≤ 1/2^237 + RMS.bill q n d := by
  have h := (Rat.cast_le (K := ℝ)).mpr charge.2
  push_cast at h
  exact (base rows t z z i i d q n hn).trans
    (add_le_add ((add_le_add le_rfl (layers rows t z z i i ready).2).trans h) le_rfl)
end Circuit.Mixed
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
