module
public import FormalProof4FHE.TFHE.PBSProfileCert
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Profile
open Triple.Dormant Coupled
open scoped Classical
variable {Y : Type} [Fintype Y] (m q : Step → Y → ℝ) (k : ℝ)

theorem combine (j : Step) (L : List Step) :
    excess (tally m (j::L)) (tally q (j::L)) k ≤
      excess (m j) (q j) k + excess (tally m L) (tally q L) k := by
  rw [excess,excess,excess,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [tally,tally]
  refine max_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _))
  refine le_trans ?_ (add_le_add (le_max_left _ _) (le_max_left _ _))
  exact le_of_eq (by ring)

/-- Pooling is always at least as strong as adding the separate costs.
No choice of normalization or independence across instructions is used. -/
theorem pooled (L : List Step) :
    excess (tally m L) (tally q L) k ≤ (L.map fun j => excess (m j) (q j) k).sum := by
  induction L with
  | nil => simp [excess,tally]
  | cons j L ih => exact (combine m q k j L).trans (add_le_add_right ih _)

theorem optimal (u v : Y → ℝ) (z : ℝ) :
    excess u v k ≤ z ↔ ∀ B : Y → Prop, portion B u ≤ k * portion B v + z := by
  constructor
  · exact fun h B => (price B u v k).trans (add_le_add_right h _)
  intro h
  have he := sub_le_iff_le_add'.mpr (h (fun y => k*v y < u y))
  rw [portion,portion,Finset.mul_sum,← Finset.sum_sub_distrib] at he
  refine le_trans ?_ he
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hy : k*v y < u y
  · rw [ite_eq_left hy,ite_eq_left hy,max_eq_left (sub_nonneg.mpr hy.le)]
  rw [ite_eq_right hy,ite_eq_right hy,max_eq_right (sub_nonpos.mpr (le_of_not_gt hy)),
    mul_zero,sub_zero]
end Circuit.Profile
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
