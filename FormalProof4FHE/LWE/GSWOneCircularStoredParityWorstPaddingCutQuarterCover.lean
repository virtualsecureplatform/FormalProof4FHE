import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutQuarterRetention

/-! # Weighted comparison when selected rows keep the genuine body -/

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




namespace Quarter

local notation "Rows" => ShortRows k D
local notation "Tape" => Edge k → Bool × Bool
local notation "Pattern" => Edge k → Bool
local notation "Vertices" => Finset (Fin N)
local notation "Edges" => Finset (Edge k)

noncomputable def noisy (f : (PairRows) → Bool) (d b : ℕ) (S : Edges) :=
  rate k f d b S (fun _ ↦ false)

theorem nonneg (f : (PairRows) → Bool) (d b : ℕ) (S : Edges) :
    0 ≤ noisy k f d b S := by
  unfold noisy rate value
  apply Finset.expect_nonneg
  intro r _
  apply Finset.expect_nonneg
  intro A _
  apply Finset.expect_nonneg
  intro s _
  apply Finset.expect_nonneg
  intro x _
  unfold flag
  split <;> norm_num

theorem weighted (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i))) (S : Finset (Edge i))
        (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        U.card = Amplify.dim i →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
        mass i (clique i U \ S) * noisy i f (coarseUnit i) (rootRadius i) S ≤ density f + ε i := by
  obtain ⟨ε,hε,h⟩ := shared_upper hl J
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi' U S f hu hf
  refine (retained i f _ _ S _).trans (hi' U S _ _ f hu ?_ hf)
  intro j hj
  by_cases hh : j ∈ S
  · exact Finset.mem_union_left _ hh
  exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hj,hh⟩)

theorem cover_bound (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U B : Finset (Fin (dimension i))) (S : Finset (Edge i))
        (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        U.card = Amplify.dim i → covers i B (clique i U \ S) →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
        noisy i f (coarseUnit i) (rootRadius i) S ≤ 2^B.card * (density f + ε i) := by
  obtain ⟨ε,hε,h⟩ := weighted hl J
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi' U B S f hu hc hf
  have hh := (mul_le_mul_of_nonneg_right (cover_mass i B _ hc)
    (nonneg i f (coarseUnit i) (rootRadius i) S)).trans (hi' U S f hu hf)
  rw [one_div,inv_pow,inv_mul_le_iff₀ (by positivity)] at hh
  exact hh

end Quarter

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
