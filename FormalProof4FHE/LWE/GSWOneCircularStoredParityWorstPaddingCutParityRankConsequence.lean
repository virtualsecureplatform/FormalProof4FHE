import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutParityRankDegree

/-! # A sufficient condition for the original fresh game -/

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

local notation "Delta" => Edge k → Z
local notation "Input" => Secret k → (Tr) → ℝ
local notation "Bin" => ZMod 2
local notation "Word" => Fin N → Bin
local notation "Mat" => Matrix (Fin N) (Fin m) (ZMod 2)
namespace Blur

open ProbeSpan (form plus)

attribute [local irreducible] coarseLoss missingRate rareRate

theorem circular_of_parity_gap (hl : Hard dimension)
    (h : ∀ J : Polynomial ℕ, ∃ A R : Polynomial ℕ, ∀ᶠ i in atTop,
      ∀ g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Secret i,
        (∀ o, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i))
          {fun Y ↦ g Y o} (J.eval i)) →
        4 * ((R.eval i : ℕ):ℝ) * coarseLoss i (coarseUnit i) g (rootRadius i) < 1 →
        ∃ U : Finset (Fin (dimension i)), U.card = hiddenSize i ∧
          1 ≤ ((R.eval i : ℕ):ℝ) * (missingRate i g U / 2 - rareRate i g U (A.eval i))) : Circular := by
  apply circular_of_coarse_loss hl
  intro J
  obtain ⟨A,R,hR⟩ := h J
  obtain ⟨ε,hε,hs⟩ := parity_gap hl J A
  refine ⟨4*R,?_⟩
  filter_upwards [hR,hs,eventually_small (scaled (2*R) hε)] with i hi ht he
  intro g hg
  simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Nat.cast_mul,Nat.cast_ofNat] at he ⊢
  by_contra! ha
  obtain ⟨U,hu,hp⟩ := hi g hg ha
  linarith only [hp,ha,he,mul_le_mul_of_nonneg_left (ht g hg U hu) (Nat.cast_nonneg (α := ℝ) (R.eval i))]

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
