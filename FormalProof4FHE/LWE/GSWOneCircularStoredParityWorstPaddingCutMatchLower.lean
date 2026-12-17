import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMatchSecurity

/-! # Any error on a specified pair spoils the matching -/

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


theorem pair_lower {α : Type} [Fintype α] [Nonempty α] (F : α → α → Bool)
    (i j : Fin n) :
    (𝔼 x : Fin n → α, flag (F (x i) (x j) ≠ decide (i = j))) ≤ mismatch n F := by
  apply Finset.expect_le_expect
  intro x _
  unfold flag
  split
  · rename_i h
    rw [ite_eq_left (show ∃ p q, F (x p) (x q) ≠ decide (p = q) from ⟨i,j,h⟩)]
  split <;> norm_num

theorem errors_lower (a : Layout k m) (f : (Tr) → Bool) (b : ℕ) (hb : 2 ≤ b) :
    genuineReject k f (coarseUnit k) (rootRadius k) + wrong k a f ≤ 2 * errors k a f b := by
  let i : Fin b := ⟨0,by omega⟩
  let j : Fin b := ⟨1,by omega⟩
  have h : i ≠ j := by simp [i,j]
  let F := probe k a f (coarseUnit k) (rootRadius k)
  rw [two_mul]
  apply add_le_add
  · rw [← diagonal k a,← index_mean i (fun x ↦ flag (F x x = false))]
    simpa [F,errors] using pair_lower F i i
  unfold wrong
  rw [← pair_mean i j h (fun x y ↦ flag (F x y = true))]
  simpa [F,errors,h] using pair_lower F i j

theorem errors_upper (a : Layout k m) (f : (Tr) → Bool) (b : ℕ) :
    errors k a f b ≤ (b : ℝ)^2 *
      (genuineReject k f (coarseUnit k) (rootRadius k) + wrong k a f) := by
  rw [← diagonal k a]
  exact batch_bound b _

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
