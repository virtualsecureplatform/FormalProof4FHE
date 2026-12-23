import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstMerge

/-! # One deterministic circuit for every secret with a single fresh key -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open IntervalCover.Circuit.Gates.Decode (unpack)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWBinaryRandomization (transformTranscript)
open Correction.Affine (Secret)
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "read" => unpack (native k) (publicSamples k)
local notation "φ" => shape (native k) N (publicSamples k)
local notation "ω" => GSWMixedStoredView.weight (native k) N (publicSamples k)
local notation "blind" => ($ᵗ Secret k)
local notation "idealErr" => UniformInterval.draw (modulus k) (wideRadius k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k)
variable (f : Guess k) (s b : Secret k)

open IntervalCover.Circuit.Gates (gatePoly)

noncomputable def costPoly (B p : Polynomial ℕ) :=
  mergeSize (gatePoly 0 B + 1) (batchLength p)

noncomputable def error := (1/2:ℝ)^k + loss k

theorem uniform (B p : Polynomial ℕ) (hf : Fits k f (B.eval k)) (hp : 0 < p.eval k) :
    ∃ g : Guess k, Fits k g ((costPoly B p).eval k) ∧
      ∀ s, 3 ≤ k → wins k f ≤ score k g s + error k + ((p.eval k:ℕ):ℝ)⁻¹ := by
  obtain ⟨g,hg,hu⟩ := menu k f B hf p hp
  refine ⟨merge k g,merge_size k g _ _ rfl hg,fun t hk ↦ ?_⟩
  obtain ⟨i,hi⟩ := hu t
  unfold error
  linarith [merge_bound k t g hk i]

theorem positive : 0 ≤ error k := by unfold error loss; positivity

theorem error_small : negligible (fun j ↦ ENNReal.ofReal (error j)) := by
  apply negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible
  refine negligible_of_le ?_ (negligible_polynomial_mul DiscreteGaussianTail.half_pow_negligible
    (Polynomial.C 2 * rowPolynomial))
  intro j
  rw [Polynomial.eval_mul,Polynomial.eval_C,rowPolynomial_eval,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),Nat.cast_mul,
    Nat.cast_ofNat]
  apply ENNReal.ofReal_le_ofReal
  unfold loss
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  unfold retries scale
  nlinarith

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
