import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutGeometricMixed

/-! # Security on graphs with missing edges charged by independent-set probability -/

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




namespace Geometric

open Quarter (clique)
local notation "Rows" => ShortRows k D
local notation "w₀" => (width k - cutoff k)
local notation "Vertices" => Finset (Fin N)
local notation "Edges" => Finset (Edge k)
local notation "Random" => Coin w₀
local notation "Tape" => Edge k → Random
local notation "Offset" => Edge k → Z

theorem retain (U : Vertices) (f : (PairRows) → Bool) (d b : ℕ) (S : Edges) :
    Quarter.mass k (clique k U \ S) * rate k f d b S 0 ≤ mixed k U f d b S := by
  rw [Quarter.mass,Finset.expect_mul,mixed]
  apply Finset.expect_le_expect
  intro w _
  by_cases hw : Quarter.clean k (clique k U \ S) w
  · rw [flag,ite_eq_left hw,one_mul]
    simp only [clean k U S w hw,rate,value,le_refl]
  rw [flag,ite_eq_right hw,zero_mul]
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
        Quarter.mass i (clique i U \ S) * rate i f (coarseUnit i) (rootRadius i) S 0 ≤
          density f + ε i := by
  obtain ⟨ε,hε,h⟩ := outer_coarse_upper_of_bound (Amplify.amplified hl) 0 J
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi' U S f hu hf
  refine (retain i U f _ _ S).trans ?_
  rw [mixed_law]
  apply Finset.expect_le Finset.univ_nonempty
  intro w _
  apply Finset.expect_le Finset.univ_nonempty
  intro r _
  have hb := hi' U (fun t _ ↦ joined i U S w r t) (fun _ ↦ f) hu
    (by rw [Polynomial.eval_zero]; exact fun _ ↦ flat_plan i _ _ _) (fun _ ↦ hf)
  simpa only [outerDensity,Finset.expect_const Finset.univ_nonempty] using hb

end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
