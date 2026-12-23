import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurPairedSelect

/-! # Tail bound for same-color matches -/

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

variable (a : Layout k m)

theorem enough (h : 12 * Amplify.dim k ≤ a.U.card) :
    rareThreshold k a.U.card (a.U.card - 3 * Amplify.dim k) := by
  have hd := dim_lower k
  refine ⟨by omega,by omega,?_⟩
  have h₁ : 8*(k+1) ≤ a.U.card := by omega
  have h₂ : a.U.card ≤ 2*(2*(a.U.card - 3 * Amplify.dim k) - a.U.card) := by omega
  nlinarith only [Nat.mul_le_mul_left a.U.card h₁,Nat.pow_le_pow_left h₂ 2]

theorem rare (h : 12 * Amplify.dim k ≤ a.U.card) :
    (𝔼 t, flag ((aligned k a t).card < 3 * Amplify.dim k)) ≤ Real.exp (-(k+1:ℝ)) := by
  refine le_trans ?_ (hit_tail k a.U (fun _ ↦ true) _ (enough k a h))
  apply Finset.expect_le_expect
  intro t _
  have ht := match_count k a t
  unfold flag
  split <;> split <;> norm_num
  omega


end Blur.Binary.Paired

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
