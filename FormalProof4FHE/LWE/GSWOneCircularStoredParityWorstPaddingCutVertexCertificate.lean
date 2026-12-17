import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutVertexMatch

/-! # Recovery certificates with arbitrary vertex choices on the genuine equations -/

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


def vertexCertificate (R : Observation k) (p : ℕ) (g : Fin m → System k → Secret k)
    (s : Secret k) (e : NoiseT) (A : Coefficients k) :=
  ∃ U : Finset (Fin N), 2^U.card ≤ p ∧ ∀ t : Secret k,
    sameObservation k R (equations k A s e) (vertexRows k A s e t) →
    allIncident k U (equations k A s e) (vertexRows k A s e t) →
    ∃ a, g a (vertexRows k A s e t) = s

noncomputable def certifiedHit (hk : 3 ≤ k) (r : Slots k) (R : Observation k)
    (p : ℕ) (g : Fin m → System k → Secret k) :=
  rowMean k hk r (fun s e A ↦ flag (vertexCertificate k R p g s e A))

noncomputable def vertexHit (hk : 3 ≤ k) (r : Slots k) (g : Fin m → System k → Secret k) :=
  rowMean k hk r (fun s e A ↦ 𝔼 t : Secret k, flag (∃ a, g a (vertexRows k A s e t) = s))

theorem vertex_cert_cost (R : Observation k) (hr : regularObservation k R) (p : ℕ)
    (g : Fin m → System k → Secret k) (s : Secret k) (e : NoiseT) (A : Coefficients k)
    (hc : vertexCertificate k R p g s e A) :
    1 ≤ (p:ℝ) * vertexPrice k R s (equations k A s e) *
      (𝔼 t : Secret k, flag (∃ a, g a (vertexRows k A s e t) = s)) := by
  obtain ⟨U,hu,ht⟩ := hc
  let V := requiredVertices k R s (equations k A s e) U
  rw [← match_weight k V s]
  have hp : 0 ≤ vertexPrice k R s (equations k A s e) := by
    apply Finset.prod_nonneg
    intro j _
    unfold vertexFactor
    split <;> norm_num
  refine mul_le_mul ((vertex_count k R s _ U).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hu) hp)) ?_ ?_ (by positivity)
  · apply Finset.expect_le_expect
    intro t _
    by_cases h : matchingOn k V s t
    · obtain ⟨h₁,h₂⟩ := matched_rows k R hr s e A U t h
      simp [flag,h,ht t h₁ h₂]
    simp [flag,h]
    split <;> norm_num
  apply Finset.expect_nonneg
  intro t _
  unfold flag
  split <;> norm_num

theorem certified_point (R : Observation k) (hr : regularObservation k R) (p : ℕ)
    (g : Fin m → System k → Secret k) (s : Secret k) (e : NoiseT) (A : Coefficients k)
    (c : ℝ) :
    2*c*flag (vertexCertificate k R p g s e A) ≤
      (𝔼 t : Secret k, flag (∃ a, g a (vertexRows k A s e t) = s)) +
        c^2 * ((p:ℝ) * vertexPrice k R s (equations k A s e)) := by
  let x := (p:ℝ) * vertexPrice k R s (equations k A s e)
  let y := 𝔼 t : Secret k, flag (∃ a, g a (vertexRows k A s e t) = s)
  have hx : 0 ≤ x := by
    apply mul_nonneg (Nat.cast_nonneg _)
    apply Finset.prod_nonneg
    intro j _
    unfold vertexFactor
    split <;> norm_num
  have hy : 0 ≤ y := by
    apply Finset.expect_nonneg
    intro t _
    unfold flag
    split <;> norm_num
  change _ ≤ y + c^2*x
  by_cases h : vertexCertificate k R p g s e A
  · have ht : 1 ≤ x*y := vertex_cert_cost k R hr p g s e A h
    have hp : 0 < x := lt_of_le_of_ne hx (fun hz ↦ by rw [← hz,zero_mul] at ht; norm_num at ht)
    rw [flag,ite_eq_left h,mul_one]
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [ht,sq_nonneg (1-c*x)]
  rw [flag,ite_eq_right h,mul_zero]
  exact add_nonneg hy (mul_nonneg (sq_nonneg _) hx)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
