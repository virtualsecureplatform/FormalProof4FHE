import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointTotal

/-! # Decoding all coordinates with one decision threshold -/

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

noncomputable def choose (a b : ℝ) (x : Fin N → ℝ) : Secret k :=
  fun i ↦ decide (a+b < 2*x i)

theorem margin (s : Secret k) (a b : ℝ) (x : Fin N → ℝ) (ha : a ≤ 1) (hb : 0 ≤ b)
    (ε : ℝ) (hε : 0 < ε) :
    ε * (a-b-flag (choose k a b x = s)) ≤
    ε^2 + ∑ i, (x i - if s i then a else b)^2 := by
  have hp : 0 ≤ ∑ i, (x i - if s i then a else b)^2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases h : choose k a b x = s
  · rw [flag,ite_eq_left h]
    nlinarith
  rw [flag,ite_eq_right h,sub_zero]
  obtain ⟨i,hi'⟩ := Function.ne_iff.mp h
  refine le_trans ?_ (add_le_add (le_refl (ε^2))
    (Finset.single_le_sum (f := fun j ↦ (x j - if s j then a else b)^2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)))
  cases hs : s i
  · simp [choose,hs] at hi'
    simp only [Bool.false_eq_true,ite_false]
    nlinarith [sq_nonneg (ε - (x i-b))]
  simp [choose,hs] at hi'
  simp only [ite_true]
  nlinarith [sq_nonneg (ε - (a-x i))]

end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
