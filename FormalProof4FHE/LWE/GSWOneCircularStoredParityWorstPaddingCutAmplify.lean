import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutShearRate

/-! # Amplifying sound tests on a fraction of masks -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}



open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)



theorem amplify_membership (hk : 3 ≤ k) (J L P : Polynomial ℕ) (b : ℕ)
    (hb : (4*(2*boostRadius k b L)+2)*2 ≤ radixSize k)
    (hp : P.eval k < radixSize k) (F : System k → Bool)
    (hg : Builds (systemWires k) {F} (J.eval k)) (hf : soundTest k F (boostRadius k b L)) :
    ∃ G : System k → Bool,
      Builds (systemWires k) {G} ((boostCost (columnProbeCost J P) L).eval k) ∧
      soundTest k G b ∧
      (((L.eval k : ℕ):ℝ)+1) * (1 - maskLoss k F (boostRadius k b L) -
        1/(2:ℝ)^N - (N:ℝ)/(((P.eval k : ℕ):ℝ)+1)) * maskLoss k G b ≤ 2 := by
  have h := mask_probe_bound k _ _ F hk hb hp hf
  obtain ⟨G,hG,hs,hr⟩ := amplify_decoding k (by omega) _ L _
    (column_probe_gates k (by omega) F J P hg) b
  refine ⟨G,hG,hs,le_trans ?_ hr⟩
  apply mul_le_mul_of_nonneg_right
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [h]
  · apply Finset.expect_nonneg
    intro A _
    split <;> norm_num

attribute [local irreducible] maskLoss in
theorem amplify_fraction (hk : 3 ≤ k) (J L P : Polynomial ℕ) (b : ℕ)
    (hb : (4*(2*boostRadius k b L)+2)*2 ≤ radixSize k)
    (hp : P.eval k < radixSize k) (F : System k → Bool)
    (hg : Builds (systemWires k) {F} (J.eval k)) (hf : soundTest k F (boostRadius k b L))
    (R U : ℝ) (hr : 0 ≤ R) (hu : 0 ≤ U)
    (hs : 1 ≤ R * (1 - maskLoss k F (boostRadius k b L)))
    (he : R * (1/(2:ℝ)^N + (N:ℝ)/(((P.eval k : ℕ):ℝ)+1)) ≤ 1/2)
    (hl : 4*U*R ≤ ((L.eval k : ℕ):ℝ)+1) :
    ∃ G : System k → Bool,
      Builds (systemWires k) {G} ((boostCost (columnProbeCost J P) L).eval k) ∧
      soundTest k G b ∧ U * maskLoss k G b ≤ 1 := by
  obtain ⟨G,hG,ht,h⟩ := amplify_membership k hk J L P b hb hp F hg hf
  refine ⟨G,hG,ht,?_⟩
  let p := 1 - maskLoss k F (boostRadius k b L) -
        1/(2:ℝ)^N - (N:ℝ)/(((P.eval k : ℕ):ℝ)+1)
  have ha : 1/2 ≤ R*p := by unfold p; linarith only [hs,he]
  have hn : 0 ≤ p := by
    by_contra! hneg
    linarith only [ha,mul_nonpos_of_nonneg_of_nonpos hr hneg.le]
  have hc : 2*U ≤ (((L.eval k : ℕ):ℝ)+1)*p := by
    linarith only [mul_le_mul_of_nonneg_left ha hu,mul_le_mul_of_nonneg_right hl hn]
  have hm : 0 ≤ maskLoss k G b := by
    rw [maskLoss]
    apply Finset.expect_nonneg
    intro A _
    split <;> norm_num
  have hd := (mul_le_mul_of_nonneg_right hc hm).trans h
  linarith only [hd]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
