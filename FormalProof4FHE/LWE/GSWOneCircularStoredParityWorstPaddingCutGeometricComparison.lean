import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutGeometricWalk

/-! # A visible single increment follows from a geometric decrease -/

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

theorem small_cost (m : ℕ) :
    (𝔼 z : Random, 4 * (steps (depth (8*(m+1))) w₀ z.2 : ℝ) / (limit m:ℝ)) <
      1 / (4*((m:ℝ)+1)) := by
  let l := depth (8*(m+1))
  rw [← Finset.expect_div,← Finset.mul_expect]
  have hp : 0 < (limit m:ℝ) := by exact_mod_cast limit_pos m
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (cost l w₀) (by norm_num : (0:ℝ) ≤ 4)) hp.le) ?_
  rw [div_lt_div_iff₀ hp (by positivity)]
  simp only [limit,budget,l,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  have hn : 0 ≤ ((depth (8*(m+1)) : ℕ):ℝ) := by positivity
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hn]

theorem find_jump (m : ℕ) (F : Z → ℝ)
    (hf : 1/2 ≤ F 0) (hb : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hd : 1 / (4*((m:ℝ)+1)) ≤ F 0 - 𝔼 z, F (offset k z)) :
    jump k m F := by
  by_contra hn
  have ht := Finset.le_expect Finset.univ_nonempty
    (fun z _ ↦ pointwise k m F hn hf hb z)
  rw [Finset.expect_add_distrib] at ht
  linarith only [ht,hd,small_cost k m]

theorem row_jump (m : ℕ) (f : (PairRows) → Bool) (d b : ℕ)
    (S : Edges) (j : Edge k) (hj : j ∉ S) (hf : 1/2 ≤ rate k f d b S 0)
    (hd : 1 / (4*((m:ℝ)+1)) ≤ rate k f d b S 0 - rate k f d b (insert j S) 0) :
    jump k m (fun x ↦ rate k f d b S (Pi.single j x)) := by
  rw [add_row k f d b S j hj] at hd
  have hz : (Pi.single j (0:Z) : Offset) = 0 := by simp
  apply find_jump k m _ _ (fun _ ↦ unit_interval k f d b S _)
  · simpa only [hz] using hd
  simpa only [hz] using hf

end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
