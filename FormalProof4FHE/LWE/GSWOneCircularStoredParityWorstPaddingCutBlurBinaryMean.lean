import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurBinaryAffine

/-! # Public binary coins and the conditional affine experiment -/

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




namespace Blur.Binary

local notation "High" => ShortMasks k D
local notation "Rows" => ShortRows k D
local notation "Vec" => Fin m → Z

variable (a : Layout k m) (U : Finset (Fin (dimension k)))

noncomputable def trial (F : Secret k → (PairRows) → Bool) (d b : ℕ) (s z : Secret k) :=
  𝔼 x : Edge k → Fin (2*b+1), 𝔼 A : PairMasks,
    flag (F (maskOff k a.U s) (perturb k a z (coarseView k d A s (integerBox k b x))) = true)

noncomputable def rate (F : Secret k → (PairRows) → Bool) (d b : ℕ) :=
  𝔼 s : Secret k, 𝔼 z : Secret k, trial k a F d b s z

noncomputable def fixed (F : Secret k → (PairRows) → Bool) (d b : ℕ) (t : Secret k) :=
  𝔼 s : Secret k, trial k a F d b s (flip k s t)

theorem average (F : Secret k → (PairRows) → Bool) (d b : ℕ) :
    rate k a F d b = 𝔼 t : Secret k, fixed k a F d b t := by
  unfold rate fixed
  conv_rhs => rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun s _ ↦ reindex k s _

theorem model (F : Secret k → (PairRows) → Bool) (d b : ℕ) (t : Secret k)
    (h : U ⊆ aligned k a t) :
    fixed k a F d b t =
      outerCoarse k U (fun e _ ↦ plan k a t e) (fun e ↦ F (maskOff k a.U e)) d b := by
  unfold fixed trial outerCoarse
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro s _
  conv_rhs => rw [Finset.expect_comm]
  simp only [exterior k a U s t h]
  exact Finset.expect_congr rfl fun x _ ↦ simulate k a U s t h d (integerBox k b x)
    (fun X ↦ flag (F (maskOff k a.U s) X = true))

theorem reference (F : Secret k → (PairRows) → Bool) (t : Secret k) (h : U ⊆ aligned k a t) :
    outerDensity k U (fun e ↦ F (maskOff k a.U e)) = outerDensity k a.U F := by
  simp only [outerDensity,exterior k a U _ t h]

end Blur.Binary

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
