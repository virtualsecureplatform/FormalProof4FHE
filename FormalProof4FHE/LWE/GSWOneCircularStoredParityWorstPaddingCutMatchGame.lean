import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMatchBatch

/-! # Crossing one affine transcript with another draw's candidate bits -/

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


abbrev Draw (u b : ℕ) := (ShortMasks k u × High) × Secret k × (Edge k → Fin (2*b+1))

noncomputable def probe (a : Layout k m) (f : (PairRows) → Bool) (d b : ℕ)
    (x y : Draw k u b) :=
  f (move k a (secretOffset k a x.2.1 + -secretOffset k a y.2.1)
    (coarseView k d x.1 x.2.1 (integerBox k b x.2.2)))

omit [NeZero u] in
theorem move_zero (a : Layout k m) (X : PairRows) : move k a 0 X = X := by
  refine Prod.ext rfl ?_
  funext l
  simp [move,displacement]

theorem diagonal (a : Layout k m) (f : (PairRows) → Bool) (d b : ℕ) :
    (𝔼 x, flag (probe k a f d b x x = false)) = genuineReject k f d b := by
  simp only [Draw,← Finset.univ_product_univ,Finset.expect_product,probe,add_neg_cancel,
    move_zero,genuineReject]

theorem crossed (a : Layout k m) (f : (PairRows) → Bool) (d b : ℕ) (y : Draw k u b) :
    (𝔼 x, flag (probe k a f d b x y = true)) =
      outerCoarse k a.U (fun t _ ↦ table k a (-secretOffset k a y.2.1) t) (fun _ ↦ f) d b := by
  unfold outerCoarse
  have splitMean (F : Draw k u b → ℝ) :
      (𝔼 x, F x) = 𝔼 A : PairMasks, 𝔼 s, 𝔼 e, F (A,s,e) := by
    simp only [Draw,← Finset.univ_product_univ,Finset.expect_product]
  rw [splitMean]
  simp_rw [Finset.expect_comm (Finset.univ : Finset (PairMasks)) (Finset.univ : Finset (Secret k)),
    Finset.expect_comm (Finset.univ : Finset (PairMasks)) (Finset.univ : Finset (Edge k → Fin (2*b+1)))]
  apply Finset.expect_congr rfl
  intro s _
  apply Finset.expect_congr rfl
  intro x _
  exact actual_mean k a s _ d (integerBox k b x) (fun X ↦ flag (f X = true))

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
