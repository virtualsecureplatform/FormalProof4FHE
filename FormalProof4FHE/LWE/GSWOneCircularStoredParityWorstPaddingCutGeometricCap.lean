import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutGeometricCost

/-! # Capping long runs using an explicit polynomial walk length -/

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

def depth (m : ℕ) := 2 * (Nat.log 2 (m+1) + 1) + 5

def budget (m : ℕ) := 2 * (m * depth m + 1)

theorem fits (m : ℕ) : budget m < 2 ^ depth m := by
  let a := Nat.log 2 (m+1) + 1
  have hm : m + 1 < 2 ^ a := Nat.lt_pow_succ_log_self Nat.one_lt_two _
  have ha : a < 2 ^ a := Nat.lt_two_pow_self
  change 2 * (m * (2*a+5) + 1) < 2 ^ (2*a+5)
  rw [pow_add,mul_comm 2 a,pow_mul]
  have hb := Nat.mul_le_mul (by omega : m ≤ 2 ^ a) (by omega : a*2+5 ≤ 7 * 2^a)
  have hpos : 1 ≤ (2^a)^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  nlinarith only [hb,hpos]

theorem cost (l n : ℕ) :
    (𝔼 z : Coin n, (steps l n z.2 : ℝ)) ≤ (l:ℝ)/2 := by
  rw [← Finset.univ_product_univ,Finset.expect_product]
  simp only [step_mean,Finset.expect_const Finset.univ_nonempty]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) (by norm_num)

theorem short (l : ℕ) (z : Random) (h : steps l w₀ z.2 < 2^l - 1) :
    (steps l w₀ z.2 : Z) = offset k z := by
  have ht : run w₀ z.2 < l := by
    by_contra! hn
    rw [steps,min_eq_left hn] at h
    omega
  rw [steps,min_eq_right ht.le,Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (by positivity))]
  simp only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,offset,power]

end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
