import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurFiberAverage

/-! # Locating mixed assignments accepted by a genuine-key test -/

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




namespace Blur.Binary.Paired

local notation "ww" => ((width k - cutoff k) + (width k - cutoff k))
local notation "Row" => Fin N → T
local notation "Rows" => ShortRows k D
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

namespace Fiber

noncomputable def miss (f : (PairRows) → Bool) (d b : ℕ) (s : Secret k) :=
  𝔼 x : Edge k → Fin (2*b+1), 𝔼 A : PairMasks,
    flag (f (coarseView k d A s (integerBox k b x)) = false)

noncomputable def reject (p : Pairing k) (v : Secret k) (f : (PairRows) → Bool) (d b : ℕ) :=
  𝔼 s, miss k f d b (orient k p v s)

theorem genuine (f : (PairRows) → Bool) (d b : ℕ) :
    genuineReject k f d b = 𝔼 s, miss k f d b s := by
  unfold genuineReject miss
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun _ _ ↦ Finset.expect_comm _ _ _

attribute [local irreducible] genuineReject

theorem good (p : Pairing k) (hp : 4 * Amplify.dim k ≤ p.left.card)
    (f : (PairRows) → Bool) (d b : ℕ) (r : ℝ) (hr : r ≤ 1)
    (h : genuineReject k f d b + Real.exp (-(k+1:ℝ)) < r) :
    ∃ (q : Pairing k) (v : Secret k), q.left.card = Amplify.dim k ∧
      q.left ⊆ p.left ∧ q.next = p.next ∧ mixed k q v ∧ reject k q v f d b < r := by
  by_contra! hn
  rw [genuine] at h
  refine h.not_ge (average k p hp (miss k f d b) ?_ r hr hn)
  intro s
  unfold miss
  apply Finset.expect_nonneg
  intro x _
  apply Finset.expect_nonneg
  intro A _
  unfold flag
  split <;> norm_num

end Fiber
end Blur.Binary.Paired

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
