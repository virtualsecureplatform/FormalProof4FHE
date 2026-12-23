import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutUnitFamily

/-! # Real linear thresholds with coefficients selected by the public part -/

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

noncomputable def slopeSigns (w : PublicPart k u → Edge k → ℝ)
    (V : PublicPart k u) (j : Edge k) := decide (0 ≤ w V j)

noncomputable def highScore (w : PublicPart k u → Edge k → ℝ) (X : PairRows) :=
  ∑ j, w (publicPart k X) j * (((X.2 j).2).val : ℝ)

noncomputable def highThreshold (w : PublicPart k u → Edge k → ℝ)
    (c : PublicPart k u → ℝ) (X : PairRows) :=
  decide (c (publicPart k X) ≤ highScore k w X)

private theorem sign_extrema (x : ℝ) (a : ℕ) (z : Bool) :
    x * ((a + (if !(decide (0 ≤ x)) then 1 else 0) : ℕ) : ℝ) ≤
      x * ((a + (if z then 1 else 0) : ℕ) : ℝ) ∧
    x * ((a + (if z then 1 else 0) : ℕ) : ℝ) ≤
      x * ((a + (if decide (0 ≤ x) then 1 else 0) : ℕ) : ℝ) := by
  by_cases hx : 0 ≤ x <;> cases z <;> simp [hx] <;> linarith

omit [NeZero u] in
theorem linear_corners (w : PublicPart k u → Edge k → ℝ) (c : PublicPart k u → ℝ) :
    BetweenCorners k (slopeSigns k w) (highThreshold k w c) := by
  intro X ht z
  let term (y : Edge k → Bool) (j : Edge k) :=
    w (publicPart k X) j * ((((X.2 j).2).val + (if y j then 1 else 0) : ℕ) : ℝ)
  have he (y : Edge k → Bool) :
      highThreshold k w c (bumpBody k X y) = true ↔ c (publicPart k X) ≤ ∑ j, term y j := by
    simp only [highThreshold,decide_eq_true_eq,highScore,bump_val k X ht]
    rfl
  unfold corner
  simp only [he]
  constructor
  · intro h
    exact h.trans (Finset.sum_le_sum (fun j _ ↦
      (sign_extrema (w (publicPart k X) j) ((X.2 j).2).val (z j)).1))
  intro h
  exact h.trans (Finset.sum_le_sum (fun j _ ↦
    (sign_extrema (w (publicPart k X) j) ((X.2 j).2).val (z j)).2))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
