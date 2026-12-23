import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurRisk

/-! # Binary LWE hides products given within-group differences and high prefixes -/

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


theorem jumps_small :
    negligible (fun i ↦ ENNReal.ofReal
      ((Fintype.card (Edge i):ℝ)*jump i (prefixTag i))) := by
  refine negligible_of_eventuallyLE ?_ (scaled (size*size) DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [eventually_ge_atTop 1] with i hi
  have hl : Fintype.card (Edge i) ≤ dimension i * dimension i := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using
      (Fintype.card_le_of_injective (Subtype.val : Edge i → Fin (dimension i) × Fin (dimension i))
        Subtype.val_injective)
  apply ENNReal.ofReal_le_ofReal
  rw [Polynomial.eval_mul,size_eq,div_pow,one_pow]
  exact (mul_le_mul_of_nonneg_left (prefix_jump i hi) (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (by positivity))

theorem prefix_upper (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i)))
        (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        U.card = hiddenSize i → Tagged i U (prefixTag i) f →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
        1 - genuineReject i f (coarseUnit i) (rootRadius i) ≤ density f + ε i := by
  obtain ⟨ε,hε,h⟩ := outer_coarse_upper_of_bound (sub_outer hl) 0 J
  refine ⟨_,negligible_ofReal_add hε jumps_small,h.mono ?_⟩
  intro i hi U f hu hf hg
  let a := canonical i U
  refine (tagged_risk i a (prefixTag i) (coarseUnit i) (rootRadius i) f hf).trans ?_
  rw [← add_assoc]
  refine add_le_add ?_ le_rfl
  simpa only [outerDensity,Finset.expect_const Finset.univ_nonempty] using!
    hi U (fun t _ ↦ table i a 0 t) (fun _ ↦ f) hu
      (by rw [Polynomial.eval_zero]; exact fun _ ↦ flat_plan i _ _ _) (fun _ ↦ hg)

theorem prefix_secure (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i)))
        (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        U.card = hiddenSize i → Tagged i U (prefixTag i) f →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
        |1 - genuineReject i f (coarseUnit i) (rootRadius i) - density f| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := prefix_upper hl (J+1)
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi U f hu hf hg
  have ht := hi U f hu hf (hg.budget (by rw [Polynomial.eval_add]; omega))
  have hn := hi U (fun X ↦ !(f X)) hu
    (fun X Y hXY he ↦ congrArg Bool.not (hf X Y hXY he)) (by
      rw [Polynomial.eval_add,Polynomial.eval_one]
      exact combine hg (Builds.constant _ false) (fun x _ ↦ !x))
  exact abs_le.mpr ⟨by linarith only [hn,reject_not i f (coarseUnit i) (rootRadius i),density_not f],by linarith only [ht]⟩

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
