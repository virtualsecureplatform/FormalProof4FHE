import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMatchPair

/-! # Matching an entire batch from the two pairwise error probabilities -/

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


variable {α : Type} [Fintype α] [Nonempty α]

noncomputable def mismatch (b : ℕ) (F : α → α → Bool) :=
  𝔼 x : Fin b → α, flag (∃ i j, F (x i) (x j) ≠ decide (i = j))

theorem batch_bound (b : ℕ) (F : α → α → Bool) :
    mismatch b F ≤ (b : ℝ)^2 *
      ((𝔼 x, flag (F x x = false)) + (𝔼 x, 𝔼 y, flag (F x y = true))) := by
  let cost := fun (x : Fin b → α) (i j : Fin b) ↦ flag (F (x i) (x j) ≠ decide (i = j))
  have hn (x : Fin b → α) (i j : Fin b) : 0 ≤ cost x i j := by
    unfold cost flag
    split <;> norm_num
  have hu : mismatch b F ≤ 𝔼 x, ∑ i, ∑ j, cost x i j := by
    apply Finset.expect_le_expect
    intro x _
    unfold flag
    split
    · rename_i h
      obtain ⟨i,j,hij⟩ := h
      have hi := Finset.single_le_sum (f := fun a ↦ ∑ l, cost x a l)
        (fun a _ ↦ Finset.sum_nonneg fun l _ ↦ hn x a l) (Finset.mem_univ i)
      have hj := Finset.single_le_sum (f := cost x i) (fun l _ ↦ hn x i l) (Finset.mem_univ j)
      simpa [cost,flag,hij] using hj.trans hi
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hn x i j
  refine hu.trans ?_
  simp_rw [Finset.expect_sum_comm]
  have he (c : ℝ) : (b : ℝ)^2*c = ∑ _ : Fin b, ∑ _ : Fin b, c := by
    simp [sq,mul_assoc]
  rw [he]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  by_cases h : i = j
  · subst j
    apply le_add_of_le_of_nonneg
    · simpa [cost] using (index_mean i (fun x ↦ flag (F x x = false))).le
    exact Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦ by
      unfold flag; split <;> norm_num
  apply le_add_of_nonneg_of_le
  · exact Finset.expect_nonneg fun _ _ ↦ by unfold flag; split <;> norm_num
  simpa [cost,h] using (pair_mean i j h (fun x y ↦ flag (F x y = true))).le

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
