import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurComparison

/-! # A bound for sparse tests under shared mask displacements -/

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


theorem bound (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ m (a : Layout i m) r
        (F : Secret i → ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        a.U.card = hiddenSize i → 2*m ≤ r →
        (∀ t, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {F t} (J.eval i)) →
        accept i a r F (coarseUnit i) (rootRadius i) ≤ 2 * (outerDensity i a.U F + ε i) := by
  obtain ⟨ε,hε,hs⟩ := outer_coarse_upper_of_bound (sub_outer hl) 0 J
  refine ⟨ε,hε,hs.mono ?_⟩
  intro i hi m a r F ha hr hf
  refine (comparison i a r hr F _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine le_trans ?_ (expectation_const (noise i m (r+1)) _).le
  apply Span.mono_E
  intro z
  exact hi a.U (fun t _ ↦ table i a z t) F ha
    (by rw [Polynomial.eval_zero]; exact fun _ ↦ flat_plan i _ _ _) hf

noncomputable def smoothed (U : Finset (Fin N)) (f : (Tr) → Bool) :=
  accept k (canonical k U) (2*U.card) (fun _ ↦ f) (coarseUnit k) (rootRadius k)

theorem smooth_bound (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i)))
        (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        U.card = hiddenSize i →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
        smoothed i U f ≤ 2 * (density f + ε i) := by
  obtain ⟨ε,hε,hs⟩ := bound hl J
  refine ⟨ε,hε,hs.mono ?_⟩
  intro i hi U f hu hf
  simpa only [smoothed,outerDensity,Finset.expect_const Finset.univ_nonempty] using
    hi U.card (canonical i U) _ (fun _ ↦ f) hu le_rfl (fun _ ↦ hf)

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
