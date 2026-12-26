import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrbitLarge

open Filter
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

namespace Orbit

variable (K : AddSubgroup (Edge k → ZMod (radixSize k)))
variable (f : ShortRows k (carryMod k) × ShortRows k (radixSize k) → Bool)

noncomputable def capacity (M : Polynomial ℕ) := 2*(M+1)

noncomputable def coverBudget (M J : Polynomial ℕ) :=
  anyBudget (capacity M) (planBudget 0+J)

attribute [local irreducible] SliceScore.densityLoss

theorem loss_scale (M R : Polynomial ℕ) (hm : Fintype.card K ≤ (capacity M).eval k)
    (hd : 4 * (((((R+1)*capacity M).eval k : ℕ):ℝ)+1) * SliceScore.densityLoss k f < 1) :
    4 * (((R.eval k : ℕ):ℝ)+1) * SliceScore.densityLoss k (cover k K f) < 1 := by
  have hp : 1 ≤ (capacity M).eval k := by
    simp only [capacity,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,
      Polynomial.eval_ofNat]
    omega
  have hn : 0 ≤ SliceScore.densityLoss k f := by
    unfold SliceScore.densityLoss density genuineReject
    apply add_nonneg
    · exact Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦
        Finset.expect_nonneg fun _ _ ↦ by unfold flag; split <;> norm_num
    exact Finset.expect_nonneg fun _ _ ↦ by unfold flag; split <;> norm_num
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (cover_loss k K f hm hp) (by positivity)) ?_
  simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hd
  linarith only [hd,hn]

end Orbit
end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
