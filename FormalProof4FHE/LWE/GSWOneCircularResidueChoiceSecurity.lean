import FormalProof4FHE.LWE.GSWOneCircularResidueChoiceProjection

/-! # Security from the mean cost and success probability of transformed tables -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ResidueChoice
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily place)
open Recycle (rows encode)
open RoundTriangle (Report maskWidth tail)
open Sketch (accept)
open VectorOnly (useRange)
open RoundCarry (first carry view)

open NativeBias (uniform_average)
open GSWQuadraticPreimageGSW
open RepeatedTests (both joint)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open UpperChoice (Coins draw bottom bias error price fee)
open SparseFlip (fair_rotation)
open UpperScore (Compatible charge)

section

variable (u : AnchoredHint.Range)
local notation "f" => useRange u
local notation "wire" i:arg => RoundCarry.signals (useRange u) i

local notation "change" i:arg => RoundCarry.Input (useRange u) i → RoundCarry.Input (useRange u) i

def Family (i n q₀ : ℕ) (x y : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (Z : I → change i),
    (∀ j, Builds (wire i) (pull (Z j) (wire i)) q₀) ∧
    (𝔼 j, fairCost f i (Z j)) ≤ x ∧ (𝔼 j, realCost f i (Z j)) ≤ y ∧
    1 ≤ (n:ℝ)*(𝔼 j, rateGood f i (Z j))

theorem accurate (hl : Hard u.dim) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, Accurate f i (P.eval i) (ε i) := by
  obtain ⟨ε,he,h⟩ := RoundCarry.estimate u hl P 1
  refine ⟨ε,he,?_⟩
  filter_upwards [h] with i hi
  exact fun F hf ↦ hi Unit (by simp) (fun _ ↦ ()) (fun _ ↦ F) (fun _ ↦ hf)

theorem general (hl : Hard u.dim) (N Q : Polynomial ℕ) (x y : ℕ → ℝ)
    (hx : negligible (fun i ↦ ENNReal.ofReal (x i))) (hy : negligible (fun i ↦ ENNReal.ofReal (y i)))
    (h : ∀ᶠ i in atTop, Family u i (N.eval i) (Q.eval i) (x i) (y i)) : Circular := by
  intro P D hd
  let B := Q + NativeTriangle.budget (SparseFlip.budget P)
  obtain ⟨ε,he,h₁⟩ := accurate u hl B
  obtain ⟨δ,hδ,h₂⟩ := accurate u hl (B+B+1)
  have ha := NativeFlip.zero_to_ideal
    (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension u.upper hl) P D hd
  have hb := negligible_ofReal_add hy SparseFlip.small_loss
  have hs : negligible (fun i ↦ ENNReal.ofReal (Real.sqrt (δ i + (ε i + ε i) + x i))) := by
    apply SearchFiber.decay_of_square _ (fun _ ↦ Real.sqrt_nonneg _)
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
      (negligible_ofReal_add hδ (negligible_ofReal_add he he)) hx)
    filter_upwards [smaller] with i hi
    generalize δ i + (ε i + ε i) + x i = t
    rcases le_total 0 t with hc|hc
    · rw [Real.sq_sqrt hc]
    simp [Real.sqrt_eq_zero_of_nonpos hc]
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add ha (scaled N (negligible_ofReal_add hb hs)))
  filter_upwards [smaller,h,h₁,h₂] with i hi hc hv hw
  obtain ⟨I,hI,hN,Z,hz,hf,hr,ht⟩ := hc
  rw [Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_one,← two_mul] at hw
  have hq := combined f i hi (SparseFlip.budget P) Q (D i)
    (SparseFlip.random_gates i P _ (hd i)) Z hz hv hw hf hr
  have hp := mul_le_mul_of_nonneg_right ht (abs_nonneg (MaskLift.target i (D i)))
  rw [one_mul,mul_assoc] at hp
  have hgap := hp.trans (mul_le_mul_of_nonneg_left hq (by positivity))
  apply ENNReal.ofReal_le_ofReal
  exact (sub_le_iff_le_add.mp (abs_le.mp (MaskLift.endpoints i (D i))).2).trans
    (add_le_add le_rfl hgap)

theorem sufficient (hl : Hard u.dim) (N Q : Polynomial ℕ)
    (h : ∀ᶠ i in atTop, ∃ (Z : change i),
      Builds (wire i) (pull Z (wire i)) (Q.eval i) ∧ (∀ X, Same f i (Z X) X) ∧
      1 ≤ ((N.eval i:ℕ):ℝ) * rateGood f i Z) : Circular := by
  refine general u hl N Q (fee f) (RoundTriangle.cost f) (UpperChoice.fee_small f)
    (RoundTriangle.cost_small f) ?_
  filter_upwards [h] with i hi
  obtain ⟨Z,hz,hr,ht⟩ := hi
  refine ⟨Unit,inferInstance,inferInstance,fun _ ↦ Z,fun _ ↦ hz,?_⟩
  simp only [Finset.expect_const Finset.univ_nonempty]
  exact ⟨(bounds f i hr).1,(bounds f i hr).2,ht⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.ResidueChoice
