import FormalProof4FHE.LWE.GSWOneCircularReorderInterpolation

/-! # The interpolation error consists entirely of higher message interactions -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Extrapolate BinaryGuessCheck
open Matrix Recycle Restriction GSWSelfKey GSWSampling Prediction GSWStoredSecurityView
  GSWMixedStoredView GSWQuadraticPreimage Direct.Complement

open Interaction

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {n : ℕ}

theorem monomial_blend (U : Groups n) (x : ℝ) : blend (monomialAt U) x = x^U.card := by
  let g := fun i : Fin n ↦ if i ∈ U then (0:ℝ) else 1-x
  have h := Fintype.prod_add (fun _ : Fin n ↦ x) g
  have hl : (∏ i : Fin n, (x + g i)) = x^U.card := by
    rw [← Finset.prod_subset (Finset.subset_univ U) (by
      intro i _ hi
      simp [g,hi])]
    exact (Finset.prod_congr rfl fun i hi ↦ show x + g i = x by
      simp [g,hi]).trans (Finset.prod_const _)
  rw [← hl,h]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hs : U ⊆ S
  · have he : ∏ i ∈ Sᶜ, g i = (1-x)^(n-S.card) := by
      rw [Finset.prod_congr rfl (g := fun _ ↦ 1-x) (by
        intro i hi
        simp [g,show i ∉ U from fun hu ↦ Finset.mem_compl.mp hi (hs hu)])]
      simp [Finset.card_compl]
    simp [massAt,monomialAt,hs,he]
  · obtain ⟨i,hi,hj⟩ := Finset.not_subset.mp hs
    have he : ∏ i ∈ Sᶜ, g i = 0 :=
      Finset.prod_eq_zero (Finset.mem_compl.mpr hj) (by simp [g,hi])
    simp [monomialAt,show ¬U ⊆ S from fun h ↦ hj (h hi),he]

noncomputable def discrepancyAt (t : ℕ) (f : Groups n → ℝ) :=
  f ∅ - forecast t (blend f)

noncomputable def remainder (t : ℕ) (f : Groups n → ℝ) :=
  ∑ U ∈ Finset.univ.filter (fun U : Groups n ↦ reach t < U.card),
    Interaction.coeff f U * discrepancyAt t (monomialAt U)

theorem vanishing (t : ℕ) (U : Groups n) (hu : U.card ≤ reach t) :
    discrepancyAt t (monomialAt U) = 0 := by
  have h := reproduce (t := t) ((Polynomial.X : Polynomial ℝ)^U.card) (by simpa)
  have he : blend (monomialAt U) = fun x ↦ x^U.card := funext (monomial_blend U)
  simp only [Polynomial.eval_pow,Polynomial.eval_X] at h
  rw [discrepancyAt,he,h]
  by_cases hz : U = ∅
  · simp [hz,monomialAt]
  simp [monomialAt,hz,zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hz))]

theorem breakdown (t : ℕ) (f : Groups n → ℝ) :
    f ∅ - remainder t f = forecast t (blend f) := by
  have he (x : ℝ) : blend f x =
      ∑ U, Interaction.coeff f U * blend (monomialAt U) x := by
    unfold blend
    conv_lhs => enter [2,S,2]; rw [Interaction.expand f S]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun U _ ↦ Finset.sum_congr rfl fun S _ ↦ mul_left_comm _ _ _
  have hh : remainder t f = ∑ U, Interaction.coeff f U * discrepancyAt t (monomialAt U) := by
    unfold remainder
    refine Finset.sum_subset (Finset.filter_subset _ _) fun U hU h ↦ ?_
    rw [vanishing t U (le_of_not_gt fun h' ↦ h (Finset.mem_filter.mpr ⟨hU,h'⟩)),mul_zero]
  rw [hh]
  simp only [discrepancyAt,mul_sub,Finset.sum_sub_distrib,← Interaction.expand f ∅,
    sub_sub_cancel]
  simp only [forecast,he,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
