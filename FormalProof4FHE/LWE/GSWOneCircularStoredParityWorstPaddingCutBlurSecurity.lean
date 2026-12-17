import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurInvariant

/-! # Two-sided security when all within-group differences are available -/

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

open Disclosure.Selective.Counts (ticket_embed share share_lower)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (eventually_small scaled)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "BoxVec" => Fin (Fintype.card (Edge k)) → T

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable {q : ℕ} [NeZero q]

variable {u : ℕ} [NeZero u]
local notation "PairMasks" => ShortMasks k u × ShortMasks k D
local notation "PairRows" => ShortRows k u × ShortRows k D

local notation "Tr" => ShortRows k (carryMod k) × ShortRows k D
local notation "Src" => carryWires k (carryMod k) (lowLength k) (upperLength k)


local notation "High" => ShortMasks k D
local notation "Rows" => ShortRows k D
local notation "Vec" => Fin m → Z

namespace Blur


theorem reject_not (f : (PairRows) → Bool) (d b : ℕ) :
    genuineReject k (fun X ↦ !(f X)) d b + genuineReject k f d b = 1 := by
  have h (p : Bool) : flag ((!p) = false) + flag (p = false) = 1 := by
    cases p <;> simp [flag]
  simp only [genuineReject,← Finset.expect_add_distrib,h,Finset.expect_const Finset.univ_nonempty]

theorem invariant_upper (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i)))
        (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        U.card = hiddenSize i → Invariant i U f →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
        1 - genuineReject i f (coarseUnit i) (rootRadius i) ≤ density f + ε i := by
  obtain ⟨ε,hε,h⟩ := outer_coarse_upper_of_bound (sub_outer hl) 0 J
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi U f hu hf hg
  let a := canonical i U
  have he := invariant_reject i a (coarseUnit i) (rootRadius i) f hf
  rw [← he,add_sub_cancel_left]
  simpa only [outerDensity,Finset.expect_const Finset.univ_nonempty] using!
    hi U (fun t _ ↦ table i a 0 t) (fun _ ↦ f) hu
      (by rw [Polynomial.eval_zero]; exact fun _ ↦ flat_plan i _ _ _) (fun _ ↦ hg)

theorem invariant_secure (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i)))
        (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        U.card = hiddenSize i → Invariant i U f →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
        |1 - genuineReject i f (coarseUnit i) (rootRadius i) - density f| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := invariant_upper hl (J+1)
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi U f hu hf hg
  have ht := hi U f hu hf (hg.budget (by rw [Polynomial.eval_add]; omega))
  have hn := hi U (fun X ↦ !(f X)) hu
    (fun X Y hXY ↦ congrArg Bool.not (hf X Y hXY)) (by
      rw [Polynomial.eval_add,Polynomial.eval_one]
      exact combine hg (Builds.constant _ false) (fun x _ ↦ !x))
  exact abs_le.mpr ⟨by linarith only [hn,reject_not i f (coarseUnit i) (rootRadius i),density_not f],by linarith only [ht]⟩

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
