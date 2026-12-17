import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutGreedy

/-! # A short list of public shifts covering most original masks -/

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



abbrev ShearSeed (m : ℕ) := Coefficients k × Slopes k m × (NoiseT)

def shearStep (d : ℕ) (z : ShearSeed k m) (A : Coefficients k) :=
  A + shearLow k d z.1 + shearMask k z.2.1 z.2.2

noncomputable def decodingMass (g : System k → Secret k) (b : ℕ) :=
  𝔼 A, flag (decodes k g b A)

theorem decoding_complement (g : System k → Secret k) (b : ℕ) :
    decodingMass k g b = 1 - equationRisk k g b := by
  unfold equationRisk decodingMass
  conv_rhs => lhs; rw [← Finset.expect_const (Finset.univ_nonempty (α := Coefficients k)) (1:ℝ)]
  rw [← Finset.expect_sub_distrib]
  apply Finset.expect_congr rfl
  intro A _
  unfold flag
  split <;> simp

def shiftedSuccess (g : System k → Secret k) (b d : ℕ) (z : ShearSeed k m)
    (A : Coefficients k) := decodes k g b (shearStep k d z A)

theorem shear_cover (hk : 1 ≤ k) (hd : m < 2^d) (n : ℕ)
    (g : System k → Secret k) (b : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (hm : 1 ≤ r^2 * ((m:ℝ)+1)) :
    ∃ z : Fin n → ShearSeed k m, (1 + n * (1 - equationRisk k g b)) *
      listMiss (shiftedSuccess k g b d) z ≤ 1 + n * (N*r) := by
  rw [← decoding_complement]
  refine greedy_hits _ _ _ (Finset.expect_nonneg (by intro A _; unfold flag; split <;> norm_num)) ?_ n
  let f := fun A ↦ flag (decodes k g b A)
  have he (A) : (𝔼 z : ShearSeed k m, flag (shiftedSuccess k g b d z A)) =
      mixedMaskMean k m d f A := by
    change (𝔼 z : Coefficients k × Slopes k m × (NoiseT), f (shearStep k d z A)) = _
    rw [← Finset.univ_product_univ,Finset.expect_product]
    apply Finset.expect_congr rfl
    intro Y _
    rw [← Finset.univ_product_univ,Finset.expect_product]
    rfl
  simp only [he]
  apply shear_mixing k hk hd f _ r hr hm
  intro A
  unfold f flag
  split <;> simp

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
