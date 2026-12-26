import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointTransfer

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

namespace Rectangle

open Blur.Binary.Paired
local notation "Index" => Fin N × Fin N
local notation "Random" => Coin w₀
local notation "Tape" => (Index) → Random
local notation "Offset" => Edge k → Z
local notation "Mask" => Fin N → Z

local notation "Cells" => Finset (Index)
local notation "MatrixZ" => (Index) → Z

namespace Joint

/-! # Explicit joint recovery parameters at any omitted sensitive cell -/

def denominator (n : ℕ) := 3*(upperLength k+1)*limit n
def trials (n : ℕ) := 9*dimension k*(denominator k n)^2 + 1
def labels (n : ℕ) := Nat.log 2 (trials k n) + 1

theorem label_bound (n : ℕ) : 2^(labels k n) ≤ 2*trials k n := by
  rw [labels,pow_succ,mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by unfold trials; omega))

theorem adequate (n : ℕ) :
    cost k (Fin (labels k n) → Bool) (2^(labels k n)) ≤ (1 / (denominator k n:ℝ))^2 := by
  have hp : 0 < denominator k n := by
    have := limit_pos n
    unfold denominator
    positivity
  have ht : 9*N*(denominator k n)^2 ≤ 2^(labels k n) :=
    le_trans (Nat.le_succ _) (Nat.lt_pow_succ_log_self Nat.one_lt_two (trials k n)).le
  have hr : 9*(N:ℝ)*(denominator k n:ℝ)^2 ≤ (2:ℝ)^(labels k n) := by exact_mod_cast ht
  simp only [cost,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  field_simp
  linarith

theorem tolerance (n : ℕ) :
    (upperLength k:ℝ)*(3*(1 / (denominator k n:ℝ))) ≤ 1 / (limit n:ℝ) := by
  have hp := limit_pos n
  simp only [denominator,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  field_simp
  linarith

variable (p : Pairing k) (f : ShortRows k u × ShortRows k (radixSize k) → Bool) (d b : ℕ)

attribute [local irreducible] value recovery

theorem sensitive_recovery (hk : 1 ≤ k) (L S : Cells) (h : sensitive k p f d b L S)
    (j : Index) (hj : j ∈ L) (hs : j ∉ S) :
    let m := labels k L.card
    ∃ i < upperLength k, ∃ c : Offset, ∃ w, ∃ r : Fin (2^m) → (Fin m → Z) × Z,
      1 / (denominator k L.card:ℝ) <
        recovery k (parity k m) (scaledOffset k (pulse k p j 1) (2^i)) c
          2 w f (parityMenu k m) d b r := by
  obtain ⟨t,_,r,hd⟩ := witness k p f d b L S h j hj hs
  have hp : 0 < (1:ℝ) / (denominator k L.card:ℝ) := by
    have := limit_pos L.card
    unfold denominator
    positivity
  obtain ⟨i,hi',x,w,y,hy⟩ := list_recovery k (pulse k p j 1)
    (shift k p (retain k S (draw k r)) + pulse k p j t) f d b hk _ _ hp
    (adequate k L.card) (lt_of_le_of_lt (tolerance k L.card) hd)
  exact ⟨i,hi',_,w,y,hy⟩

end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
