import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutExteriorMatch

/-! # Cost of matching on one of several disjoint blocks -/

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


local notation "Z" => ZMod (radixSize k)

local notation "D" => radixSize k


open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block (Dimension.expand Dimension.prep)
open ProbeSpan (Order disclose)
local notation "M₀" => count k
local notation "Q₀" => modulus k
local notation "extBits" => Prediction.Bits (N-d)


noncomputable def blockScore (σ : Order d k) (g : Fin m → System k → Secret k)
    (s : Secret k) (e : NoiseT) (A : Coefficients k) :=
  𝔼 t : Secret k, flag (∃ a, g a (vertexRows k A s e (patchGuess k σ t (disclose k σ s))) = s)

theorem score_nonneg (σ : Order d k) (g : Fin m → System k → Secret k)
    (s : Secret k) (e : NoiseT) (A : Coefficients k) :
    0 ≤ blockScore k σ g s e A := by
  apply Finset.expect_nonneg
  intro t _
  unfold flag
  split <;> norm_num

theorem block_cost (R : Observation k) (hr : regularObservation k R)
    (B : Fin n → Order d k) (hb : separates k B) (hn : 0 < n) (l : ℕ)
    (g : Fin m → System k → Secret k) (s : Secret k) (e : NoiseT) (A : Coefficients k)
    (hc : vertexCertificate k R (2^(n*l)) g s e A) :
    1 ≤ (2:ℝ)^l * vertexPrice k R s (equations k A s e) *
      ∑ j, blockScore k (B j) g s e A := by
  obtain ⟨U,hu,ht⟩ := hc
  obtain ⟨j,hj⟩ := light_block k B hb hn l U ((Nat.pow_le_pow_iff_right Nat.one_lt_two).mp hu)
  let W := U ∩ inside k (B j)
  let V := requiredVertices k R s (equations k A s e) W
  rw [← match_weight k V s]
  have hp : 0 ≤ vertexPrice k R s (equations k A s e) := by
    apply Finset.prod_nonneg
    intro a _
    unfold vertexFactor
    split <;> norm_num
  refine mul_le_mul ((vertex_count k R s _ W).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hp)) ?_ ?_ (by positivity)
  · refine le_trans ?_ (Finset.single_le_sum (f := fun i ↦ blockScore k (B i) g s e A)
      (fun _ _ ↦ score_nonneg k _ _ _ _ _) (Finset.mem_univ j))
    apply Finset.expect_le_expect
    intro t _
    by_cases h : matchingOn k V s t
    · have hm : matchingOn k (requiredVertices k R s (equations k A s e) U) s
          (patchGuess k (B j) t (disclose k (B j) s)) := by
        apply patch_matches
        intro i hi'
        apply h
        simp only [V,W,requiredVertices,Finset.mem_inter,Finset.mem_union] at hi' ⊢
        exact hi'.1.imp_left (fun hh ↦ ⟨hh,hi'.2⟩)
      obtain ⟨h₁,h₂⟩ := matched_rows k R hr s e A U _ hm
      simp [flag,h,ht _ h₁ h₂]
    simp [flag,h]
    split <;> norm_num
  apply Finset.expect_nonneg
  intro t _
  unfold flag
  split <;> norm_num

theorem block_point (R : Observation k) (hr : regularObservation k R)
    (B : Fin n → Order d k) (hb : separates k B) (hn : 0 < n) (l : ℕ)
    (g : Fin m → System k → Secret k) (s : Secret k) (e : NoiseT) (A : Coefficients k)
    (c : ℝ) :
    2*c*flag (vertexCertificate k R (2^(n*l)) g s e A) ≤
      (∑ j, blockScore k (B j) g s e A) +
        c^2 * ((2:ℝ)^l * vertexPrice k R s (equations k A s e)) := by
  let x := (2:ℝ)^l * vertexPrice k R s (equations k A s e)
  let y := ∑ j, blockScore k (B j) g s e A
  have hx : 0 ≤ x := by
    apply mul_nonneg (by positivity)
    apply Finset.prod_nonneg
    intro j _
    unfold vertexFactor
    split <;> norm_num
  have hy : 0 ≤ y := Finset.sum_nonneg fun _ _ ↦ score_nonneg k _ _ _ _ _
  change _ ≤ y + c^2*x
  by_cases h : vertexCertificate k R (2^(n*l)) g s e A
  · have ht : 1 ≤ x*y := block_cost k R hr B hb hn l g s e A h
    have hp : 0 < x := lt_of_le_of_ne hx (fun hz ↦ by rw [← hz,zero_mul] at ht; norm_num at ht)
    rw [flag,ite_eq_left h,mul_one]
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [ht,sq_nonneg (1-c*x)]
  rw [flag,ite_eq_right h,mul_zero]
  exact add_nonneg hy (mul_nonneg (sq_nonneg _) hx)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
