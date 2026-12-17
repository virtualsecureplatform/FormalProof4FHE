import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointPattern

/-! # Sampling an orbit using a fixed number of trials -/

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

variable {β : Type} [Fintype β] [Nonempty β] {l : ℕ} [NeZero l]

noncomputable def empirical (r : Fin l → β) (g : β → ℝ) := 𝔼 i, g (r i)

omit [NeZero l] in
theorem independent (g : β → ℝ) (hg : (𝔼 a, g a) = 0) (i j : Fin l) (h : i ≠ j) :
    (𝔼 r : Fin l → β, g (r i) * g (r j)) = 0 := by
  rw [← slope_resample (fun r : Fin l → β ↦ g (r i) * g (r j)) i]
  simp only [Function.update_self,Function.update_of_ne (Ne.symm h),← Finset.expect_mul,
    hg,zero_mul,Finset.expect_const Finset.univ_nonempty]

theorem variance (g : β → ℝ) (hg : ∀ a, g a ∈ Set.Icc (0:ℝ) 1) :
    (𝔼 r : Fin l → β, (empirical r g - 𝔼 a, g a)^2) ≤ 1 / (l:ℝ) := by
  let h := fun a ↦ g a - 𝔼 b, g b
  have he : (𝔼 a, h a) = 0 := by
    simp only [h,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty,sub_self]
  have hm (r : Fin l → β) : empirical r g - (𝔼 a, g a) = 𝔼 i, h (r i) := by
    simp only [empirical,h,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
  simp only [hm,sq,Finset.mul_expect,Finset.expect_mul]
  rw [Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro i _
  rw [Finset.expect_comm,Fintype.expect_eq_sum_div_card,Fintype.card_fin]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Finset.sum_eq_single i]
  · apply Finset.expect_le Finset.univ_nonempty
    intro r _
    have ha : 0 ≤ 𝔼 b, g b := Finset.expect_nonneg fun a _ ↦ (hg a).1
    have hb : (𝔼 b, g b) ≤ 1 := Finset.expect_le Finset.univ_nonempty fun a _ ↦ (hg a).2
    have hu := hg (r i)
    unfold h
    nlinarith [hu.1,hu.2]
  · intro j _ hj
    exact independent h he _ _ hj
  simp

end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
