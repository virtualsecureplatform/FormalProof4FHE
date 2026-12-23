module
public import FormalProof4FHE.TFHE.PBSTranscriptRecord
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Transcript
open Double Triple.Dormant
variable {X Y K : Type} [Fintype X] [Fintype K] [DecidableEq Y]
variable (f : X → Y) (g : K → Y) (P : Y → Prop)

omit [DecidableEq Y] in
/-- Retain tests on the same record throughout the column comparison. -/
theorem expand (S : Finset Y) (h : ∀ x, P (f x) → f x ∈ S) (hp : ∀ y ∈ S, P y) :
    (𝔼 x, flag (P (f x))) = ∑ y ∈ S, 𝔼 x, flag (f x = y) := by
  rw [←Finset.expect_sum_comm]
  refine Finset.expect_congr rfl ?_
  intro x _
  by_cases hx : P (f x)
  · rw [flag_true hx, Finset.sum_eq_single (f x),flag_true rfl]
    · exact fun y _ h => flag_false (Ne.symm h)
    exact fun e => (e (h x hx)).elim
  rw [flag_false hx]
  refine (Finset.sum_eq_zero fun y hy => flag_false ?_).symm
  exact fun e => hx (e.symm ▸ hp y hy)

theorem compare {B : ℕ} (hc : (Finset.univ.image f).card ≤ B)
    (hg : ∀ k, ∃ x, g k = f x) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ y, P y → (𝔼 x, flag (f x = y)) ≤ (𝔼 k, flag (g k = y)) + δ) :
    (𝔼 x, flag (P (f x))) ≤ (𝔼 k, flag (P (g k))) + B * δ := by
  classical
  let S := (Finset.univ.image f).filter P
  have hp (y) (hy : y ∈ S) : P y := (Finset.mem_filter.mp hy).2
  have hx (x) (h : P (f x)) : f x ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),h⟩
  have hk (k) : P (g k) → g k ∈ S := by
    obtain ⟨x,e⟩ := hg k
    rw [e]
    exact hx x
  rw [expand f P S hx hp,expand g P S hk hp]
  refine (Finset.sum_le_sum (s := S) fun y hy => h y (hp y hy)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans hc)) hδ)
end Circuit.Transcript
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
