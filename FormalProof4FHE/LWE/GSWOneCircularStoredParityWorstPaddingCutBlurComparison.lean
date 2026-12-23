import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurInterval

/-! # Averaging the public offsets over the secret and low errors -/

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


noncomputable def accept (a : Layout k m) (r : ℕ) (F : Secret k → (PairRows) → Bool)
    (d b : ℕ) :=
  expectation (noise k m r) (fun z ↦ 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
    𝔼 A : PairMasks, flag (F (maskOff k a.U s)
      (move k a z (coarseView k d A s (integerBox k b x))) = true))

private theorem swap {α β : Type} [Fintype α] [Fintype β] (P : ProbComp α) (G : α → β → ℝ) :
    expectation P (fun z ↦ 𝔼 t, G z t) = 𝔼 t, expectation P (fun z ↦ G z t) := by
  simp only [expectation,Finset.expect_sum_comm,← Finset.mul_expect]

theorem comparison (a : Layout k m) (r : ℕ) (hr : 2*m ≤ r)
    (F : Secret k → (PairRows) → Bool) (d b : ℕ) :
    accept k a r F d b ≤
      2 * expectation (noise k m (r+1)) (fun z ↦
        outerCoarse k a.U (fun t _ ↦ table k a z t) F d b) := by
  unfold accept outerCoarse
  simp_rw [Finset.expect_comm (Finset.univ : Finset (PairMasks)) (Finset.univ : Finset (Secret k)),
    Finset.expect_comm (Finset.univ : Finset (PairMasks)) (Finset.univ : Finset (Edge k → Fin (2*b+1)))]
  rw [swap,swap (noise k m (r+1)),Finset.mul_expect]
  apply Finset.expect_le_expect
  intro s _
  rw [swap,swap (noise k m (r+1)),Finset.mul_expect]
  apply Finset.expect_le_expect
  intro x _
  exact single_bound k a s r hr d (integerBox k b x) (F (maskOff k a.U s))

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
