import FormalProof4FHE.LWE.GSWOneCircularReorderDilate

/-! # Scaling the message table before the block comparison -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Extrapolate BinaryGuessCheck
open Matrix Recycle Restriction GSWSelfKey GSWSampling Prediction GSWStoredSecurityView
  GSWMixedStoredView GSWQuadraticPreimage Direct.Complement

open Interaction

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

open Filter
open scoped Topology

variable {n m u : ℕ} (f : Groups n → ℝ)

noncomputable def scaleTable (x : ℝ) (S : Groups n) :=
  ∑ U, (Interaction.coeff f U * x^U.card) * monomialAt U S

theorem scale_coeff (x : ℝ) (U : Groups n) :
    Interaction.coeff (scaleTable f x) U = Interaction.coeff f U * x^U.card := by
  rw [← one_mul (Interaction.coeff _ U)]
  exact Internal.Shuffle.unique _ (fun A ↦ Interaction.coeff f A * x^A.card) _
    (fun S ↦ one_mul _) U

theorem scale_total (x : ℝ) (j : ℕ) :
    Color.total (scaleTable f x) j = Color.total f j * x^j := by
  rw [Color.total,Color.total,Finset.sum_mul]
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  rw [scale_coeff,(Finset.mem_filter.mp hU).2]

theorem scale_zero (x : ℝ) : scaleTable f x ∅ = f ∅ := by
  conv_rhs => rw [Interaction.expand f ∅]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  by_cases h : U = ∅ <;> simp [h,monomialAt]

theorem blend_expansion (x : ℝ) :
    blend f x = ∑ U, Interaction.coeff f U * x^U.card := by
  unfold blend
  conv_lhs => enter [2,S,2]; rw [Interaction.expand f S]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [← monomial_blend U,blend,Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ ↦ mul_left_comm _ _ _

theorem scale_restrict (x p : ℝ) (e : Fin m ↪ Fin n) :
    blend (fun S ↦ scaleTable f x (S.map e)) p =
      blend (fun S ↦ f (S.map e)) (x*p) := by
  rw [blend_expansion,blend_expansion]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [restrict_coeff,restrict_coeff,scale_coeff,Finset.card_map,mul_pow,mul_assoc]

theorem scale_prune (hu : 2 ≤ u) (hm : m ≤ n) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |pooled u m (scaleTable f x) - ∑ j ∈ exceptional f u m,
      (Color.total f j * kernelAt u j * share n m j) * x^j| ≤
        ((n+1:ℕ):ℝ) * (u:ℝ)^8 * (1/2)^reach u := by
  have he : exceptional (scaleTable f x) u m ⊆ exceptional f u m := by
    intro j h
    obtain ⟨hj,hr,hc⟩ := Finset.mem_filter.mp h
    rw [scale_total,abs_mul,abs_pow,abs_of_nonneg hx.1] at hc
    exact Finset.mem_filter.mpr ⟨hj,hr,hc.trans_le
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _)
        (pow_le_one₀ hx.1 hx.2)) (by unfold share; positivity))⟩
  have h := prune_superset (scaleTable f x) _ he (Finset.filter_subset _ _) hu hm
  refine le_trans (le_of_eq ?_) h
  congr 2
  exact Finset.sum_congr rfl fun j _ ↦ by rw [scale_total]; ring

theorem scaled_rate (hu : 3 ≤ u) (x : ℝ) (hx : x ∈ Set.Icc (3/4:ℝ) 1) (i : ℕ) :
    x * pointAt u i ∈ Set.Icc (0:ℝ) 1 ∧ 2 ≤ (u:ℝ)^2 * (x * pointAt u i) := by
  let a := Polynomial.Chebyshev.node (reach u) i
  have ha : a ∈ Set.Icc (-1:ℝ) 1 := Polynomial.Chebyshev.node_mem_Icc
  have hp : pointAt u i ∈ Set.Icc (0:ℝ) 1 := (rate (by omega : 2 ≤ u) a ha).1
  have hx0 : 0 ≤ x := by linarith [hx.1]
  refine ⟨⟨mul_nonneg hx0 hp.1,(mul_le_of_le_one_right hx0 hp.2).trans hx.2⟩,?_⟩
  have hs : 8 ≤ (u:ℝ)^2 := by exact_mod_cast (show 8 ≤ u^2 by nlinarith)
  have hz : 1 ≤ edgePoint u := Real.one_le_cosh _
  have hr : 8/3 ≤ (u:ℝ)^2 * pointAt u i := by
    change 8/3 ≤ (u:ℝ)^2 * ((edgePoint u - a)/(edgePoint u + 1))
    rw [← mul_div_assoc,le_div_iff₀ (by linarith : 0 < edgePoint u + 1)]
    nlinarith [edge_lower (show 2 ≤ u by omega),mul_nonneg (sub_nonneg.mpr hs)
      (sub_nonneg.mpr hz),mul_nonneg (sq_nonneg (u:ℝ)) (sub_nonneg.mpr ha.2)]
  rw [mul_left_comm]
  nlinarith [hx.1]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
