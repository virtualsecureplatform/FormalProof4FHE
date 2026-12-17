import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSlideBox

/-! # Uniform upper bound after averaging public offsets -/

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

local notation "Offsets" => Edge k → ℕ

noncomputable def genuineYes (f : (PairRows) → Bool) (d b : ℕ) :=
  𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
    flag (f (coarseView k d A s (integerBox k b x)) = true)

theorem yes_eq (f : (PairRows) → Bool) (d b : ℕ) :
    genuineYes k f d b = 1 - genuineReject k f d b := by
  unfold genuineYes genuineReject
  rw [← Finset.expect_const (Finset.univ_nonempty (α := PairMasks)) (1:ℝ),
    ← Finset.expect_sub_distrib]
  apply Finset.expect_congr rfl
  intro A _
  rw [← Finset.expect_const (Finset.univ_nonempty (α := Secret k)) (1:ℝ),
    ← Finset.expect_sub_distrib]
  apply Finset.expect_congr rfl
  intro s _
  rw [← Finset.expect_const (Finset.univ_nonempty (α := Edge k → Fin (2*b+1))) (1:ℝ),
    ← Finset.expect_sub_distrib]
  apply Finset.expect_congr rfl
  intro x _
  cases f (coarseView k d A s (integerBox k b x)) <;> simp [flag]

private theorem slide_comm {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → ℝ) :
    (𝔼 a, 𝔼 b, 𝔼 c, 𝔼 d, F a b c d) = 𝔼 b, 𝔼 c, 𝔼 d, 𝔼 a, F a b c d := by
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro b _
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro c _
  rw [Finset.expect_comm]

theorem slide_upper (r : ℕ) (hr : 2*E₀ ≤ r) (f : (PairRows) → Bool) (d b : ℕ)
    (c : ℝ) (hc : ∀ z : Offsets, affineAccept k (fun _ ↦ offsetTable k z) f d b ≤ c) :
    (𝔼 x : Edge k → Fin (2*r+1),
      genuineYes k (f ∘ slide k (fun j ↦ (x j).val)) d b) ≤ 2*c := by
  have hh := Finset.expect_le (Finset.univ_nonempty (α := Edge k → Fin (2*(r+1)+1)))
    (fun y _ ↦ hc (fun j ↦ (y j).val))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2))
  unfold genuineYes affineAccept
  conv_lhs => rw [slide_comm]
  conv_rhs => rhs; rw [slide_comm]
  simp only [Finset.mul_expect]
  refine Finset.expect_le_expect fun A _ ↦ Finset.expect_le_expect fun s _ ↦
    Finset.expect_le_expect fun x _ ↦ ?_
  rw [← Finset.mul_expect]
  exact offset_dominate k r hr s (coarseView k d A s (integerBox k b x)) f

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
