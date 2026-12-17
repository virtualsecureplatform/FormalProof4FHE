import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleArray
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Diagonal support of a matrix is controlled by rank and off-diagonal support -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical


section Packing
variable {ι Y : Type} [Fintype ι] {𝕜 : Type} [Field 𝕜]

noncomputable def nz (a : 𝕜) : ℝ := if a = 0 then 0 else 1

theorem nz_nonneg (a : 𝕜) : 0 ≤ nz a := by unfold nz; split <;> simp

def lone (M : Matrix ι ι 𝕜) (i : ι) : Prop :=
  M i i ≠ 0 ∧ ∀ j, i ≠ j → M i j = 0

theorem lone_le (M : Matrix ι ι 𝕜) :
    Fintype.card {i // lone M i} ≤ M.rank := by
  let e := fun i : {i // lone M i} ↦ i.val
  let v := fun i ↦ M (e i) (e i)
  have he : M.submatrix e e = Matrix.diagonal v := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [v]
    rw [Matrix.diagonal_apply_ne _ h]
    exact i.property.2 _ (fun hh ↦ h (Subtype.ext hh))
  have hr := M.rank_submatrix_le e e
  rw [he,Matrix.rank_diagonal] at hr
  exact (Fintype.card_le_of_injective
    (fun i ↦ (⟨i,i.property.1⟩ : {i // v i ≠ 0}))
    (fun _ _ h ↦ congrArg Subtype.val h)).trans hr

noncomputable def outside (M : Matrix ι ι 𝕜) (i j : ι) :=
  if i = j then 0 else nz (M i j)

theorem packing (M : Matrix ι ι 𝕜) :
    ∑ i, nz (M i i) ≤ (M.rank:ℝ) + ∑ i, ∑ j, outside M i j := by
  have hn (i j) (_ : j ∈ Finset.univ) : 0 ≤ outside M i j := by
    unfold outside; split
    · exact le_rfl
    exact nz_nonneg _
  have hp (i) : nz (M i i) ≤ (if lone M i then 1 else 0) + ∑ j, outside M i j := by
    have hs := Finset.sum_nonneg (hn i)
    by_cases h : M i i = 0
    · simp [nz,h,lone,hs]
    by_cases hi : lone M i
    · simp [hi,nz,h,hs]
    obtain ⟨j,hj,hm⟩ : ∃ j, i ≠ j ∧ M i j ≠ 0 := by
      by_contra! ht
      exact hi ⟨h,ht⟩
    have he := Finset.single_le_sum (hn i) (Finset.mem_univ j)
    rw [show outside M i j = 1 by simp [outside,hj,nz,hm]] at he
    simpa [nz,h,hi] using he
  apply (Finset.sum_le_sum (fun i _ ↦ hp i)).trans
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ le_rfl
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  have he := lone_le M
  rw [Fintype.card_subtype] at he
  exact_mod_cast he

end Packing

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
