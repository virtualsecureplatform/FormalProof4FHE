import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointOrthogonal

/-! # A squared error bound before averaging over the direction -/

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

variable {α β ι : Type} [AddCommGroup α] [Fintype α] [AddCommGroup β] [Fintype β]

theorem energy [Fintype ι] (L : ι → β →+ α) (z : α)
    (hs : ∀ i j, i ≠ j → ∃ a, L i a = z + L j a)
    (f : α → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    (∑ i, 𝔼 x, (delta z (line (L i) f) x)^2) ≤ 1 := by
  let g := delta z f
  let U := fun i ↦ line (L i) g
  let P := fun x ↦ ∑ i, U i x
  have ha : (𝔼 x, (P x)^2) = ∑ i, 𝔼 x, (U i x)^2 := by
    simp only [P,sq,Finset.sum_mul,Finset.mul_sum,Finset.expect_sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · exact fun j _ hj ↦ orthogonal L z hs f _ _ hj
    simp
  have hb : (𝔼 x, g x * P x) = ∑ i, 𝔼 x, (U i x)^2 := by
    simp only [P,Finset.mul_sum,Finset.expect_sum_comm,U,project]
  have hc : (𝔼 x, (g x)^2) ≤ 1 := by
    apply Finset.expect_le Finset.univ_nonempty
    intro x _
    have h : |g x| ≤ 1 := by
      unfold g delta
      rw [abs_le]
      constructor <;> linarith [(hf x).1,(hf x).2,(hf (x+z)).1,(hf (x+z)).2]
    simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
  have hd : (𝔼 x, 2 * (g x * P x)) ≤ 𝔼 x, ((g x)^2 + (P x)^2) :=
    Finset.expect_le_expect fun x _ ↦ by nlinarith [sq_nonneg (g x - P x)]
  rw [← Finset.mul_expect,Finset.expect_add_distrib,ha,hb] at hd
  simp only [← commute]
  change (∑ i, 𝔼 x, (U i x)^2) ≤ 1
  linarith

end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
