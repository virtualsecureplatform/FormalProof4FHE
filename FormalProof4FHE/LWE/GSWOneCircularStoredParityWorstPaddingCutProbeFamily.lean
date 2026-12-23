import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAmplify

/-! # Polynomial probe counts and radius inflation -/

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



open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled eventually_small)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

noncomputable def probeCount (R : Polynomial ℕ) := 4 * size * R

noncomputable def largeRadius (Q L : Polynomial ℕ) := Q + size * (2 * spreadSize L)

theorem large_radius_eval (Q L : Polynomial ℕ) :
    (largeRadius Q L).eval k = boostRadius k (Q.eval k) L := by
  simp only [largeRadius,boostRadius,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_ofNat,size_eq]

theorem probe_eventually (R : Polynomial ℕ) :
    ∀ᶠ i in atTop, (probeCount R).eval i < radixSize i ∧
      ((R.eval i : ℕ):ℝ) * (1/(2:ℝ)^dimension i +
        (dimension i : ℝ)/((((probeCount R).eval i : ℕ):ℝ)+1)) ≤ 1/2 := by
  filter_upwards [separated_eventually (probeCount R),
    eventually_small (scaled (2*R) collision_small)] with i hp he
  refine ⟨by omega,?_⟩
  simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Nat.cast_mul,Nat.cast_ofNat] at he
  rw [mul_add]
  have h : ((R.eval i : ℕ):ℝ) * (1/(2:ℝ)^dimension i) ≤ 1/4 := by
    rw [div_eq_mul_inv] at he ⊢
    linarith only [he]
  have h' : ((R.eval i : ℕ):ℝ) *
      ((dimension i : ℝ)/((((probeCount R).eval i : ℕ):ℝ)+1)) ≤ 1/4 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    simp only [probeCount,Polynomial.eval_mul,Polynomial.eval_ofNat,size_eq,
      Nat.cast_mul,Nat.cast_ofNat]
    linarith
  linarith only [h,h']

theorem radius_eventually (Q : Polynomial ℕ) :
    ∀ᶠ i in atTop, (4*(2*Q.eval i)+2)*2 ≤ radixSize i := by
  filter_upwards [separated_eventually (4*(2*Q)+2)] with i h
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat] at h
  omega

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
