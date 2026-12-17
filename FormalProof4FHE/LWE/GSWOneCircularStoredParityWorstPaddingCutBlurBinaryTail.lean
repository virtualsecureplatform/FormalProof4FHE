import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurBinaryMean

/-! # Few tapes leave too few matching coordinates -/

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

theorem match_count (t : Secret k) :
    (aligned k a t).card + hitCount k a.U t (fun _ ↦ true) = a.U.card := by
  rw [aligned,hitCount,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  simpa only [Bool.not_eq_false] using
    Finset.card_filter_add_card_filter_not (s := a.U) (p := fun i ↦ t i = false)

theorem dim_lower : 2*(k+1) ≤ Amplify.dim k := by
  rw [Amplify.dim,dim_formula]
  apply Nat.mul_le_mul_left
  have ht := Mini.Remix.square_bound k
  exact (by omega : k+1 ≤ Mini.Remix.atRoot k ^ 2).trans
    ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)))

theorem enough (h : 4 * Amplify.dim k ≤ a.U.card) :
    rareThreshold k a.U.card (a.U.card - Amplify.dim k) := by
  have hd := dim_lower k
  refine ⟨by omega,by omega,?_⟩
  have h₁ : 8*(k+1) ≤ a.U.card := by omega
  have h₂ : a.U.card ≤ 2*(2*(a.U.card - Amplify.dim k) - a.U.card) := by omega
  nlinarith only [Nat.mul_le_mul_left a.U.card h₁,Nat.pow_le_pow_left h₂ 2]

theorem rare (h : 4 * Amplify.dim k ≤ a.U.card) :
    (𝔼 t, flag ((aligned k a t).card < Amplify.dim k)) ≤ Real.exp (-(k+1:ℝ)) := by
  refine le_trans ?_ (hit_tail k a.U (fun _ ↦ true) _ (enough k a h))
  apply Finset.expect_le_expect
  intro t _
  have ht := match_count k a t
  unfold flag
  split <;> split <;> norm_num
  omega

end Blur.Binary

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
