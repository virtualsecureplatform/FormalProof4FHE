import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlockRisk

/-! # One fixed secret per decoder suffices on the quartic block -/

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


theorem circular_of_fixedRisk (hl : Hard dimension)
    (h : ∀ J : Polynomial ℕ, ∃ R : Polynomial ℕ, ∀ᶠ i in atTop,
      ∀ g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Secret i,
        (∀ o, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i))
          {fun X ↦ g X o} (J.eval i)) →
        ∃ s : Secret i, supportedSecret i s ∧ s ≠ (fun _ ↦ false) ∧
          1 ≤ ((R.eval i : ℕ):ℝ) * fixedRisk i (coarseUnit i) g (rootRadius i) s) :
    Circular := by
  apply circular_of_block hl
  intro J
  obtain ⟨R,hR⟩ := h J
  refine ⟨2*R,?_⟩
  filter_upwards [hR,coarse_small R] with i hi he
  intro g hg
  obtain ⟨s,hs,hn,hp⟩ := hi g hg
  have ht := hp.trans (mul_le_mul_of_nonneg_left
    (fixedRisk_le i (coarseUnit i) (by unfold coarseUnit; positivity) g (rootRadius i) s hs hn)
    (Nat.cast_nonneg _))
  rw [Polynomial.eval_mul,Polynomial.eval_ofNat,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [ht,he]

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
