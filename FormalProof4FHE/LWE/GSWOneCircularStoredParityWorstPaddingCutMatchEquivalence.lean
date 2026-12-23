import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMatchCriterion

/-! # Matching hardness and weak density are equivalent for polynomial batches -/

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


theorem matching_iff (hl : Hard dimension) (B : Polynomial ℕ)
    (hb : ∀ᶠ i in atTop, 2 ≤ B.eval i) : MatchingHard B ↔ WeakDensity := by
  refine ⟨density_of_matching hl B,?_⟩
  intro h J
  obtain ⟨R,hR⟩ := h J
  obtain ⟨ε,hε,hs⟩ := wrong_close hl J
  refine ⟨4*R,?_⟩
  filter_upwards [hR,hs,eventually_small (scaled (2*R) hε),hidden_sparse 1,hb]
    with i hi ht he hu hiB
  intro f hf
  obtain ⟨U,_,hc⟩ := Finset.exists_subset_card_eq
    (show hiddenSize i ≤ (Finset.univ : Finset (Fin (dimension i))).card by simpa using hu)
  refine ⟨U,hc,?_⟩
  have hw := (abs_le.mp (ht _ (canonical i U) f hc hf)).1
  have hlower := errors_lower i (canonical i U) f _ hiB
  simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Nat.cast_mul,Nat.cast_ofNat] at he ⊢
  have hr := Nat.cast_nonneg (α := ℝ) (R.eval i)
  linarith only [hi f hf,he,mul_le_mul_of_nonneg_left hw hr,
    mul_le_mul_of_nonneg_left hlower hr]

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
