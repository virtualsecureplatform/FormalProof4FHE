import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurPrefix

/-! # Accounting for high digit carries without altering the genuine sampler -/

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


omit [NeZero u] in
theorem tag_bound (a : Layout k m) (tag : Z → ℕ) (f : (PairRows) → Bool)
    (hf : Tagged k a.U tag f) (X : PairRows) (s : Secret k) :
    flag (f X = true) ≤ flag (f (move k a (secretOffset k a s) X) = true) +
      edgesCost k tag (fun l ↦ (X.2 l).1) := by
  let F := fun l ↦ flag (changes k tag ((X.2 l).1 l.val.1))
  have hn (l) : 0 ≤ F l := by unfold F flag; split <;> norm_num
  by_cases h : ∀ l, ¬changes k tag ((X.2 l).1 l.val.1)
  · rw [hf _ _ (move_visible k a _ X) (safe_tag k a tag X s h)]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun l _ ↦ hn l)
  push Not at h
  obtain ⟨l,hl⟩ := h
  have he : 1 ≤ edgesCost k tag (fun l ↦ (X.2 l).1) := by
    refine le_trans ?_ (Finset.single_le_sum (f := F) (fun i _ ↦ hn i) (Finset.mem_univ l))
    exact (show F l = 1 from ite_eq_left hl).ge
  exact le_trans (by unfold flag; split <;> norm_num : flag (f X = true) ≤ 1)
    (he.trans (le_add_of_nonneg_left (by unfold flag; split <;> norm_num)))

theorem tagged_mean (a : Layout k m) (tag : Z → ℕ) (s : Secret k)
    (d : ℕ) (e : Edge k → ℤ) (f : (PairRows) → Bool) (hf : Tagged k a.U tag f) :
    (𝔼 A : PairMasks, flag (f (coarseView k d A s e) = true)) ≤
      (𝔼 A : PairMasks, flag (f (respond k (fun _ ↦ table k a 0 (maskOff k a.U s)) s
        (deletePair k s (coarseView k d A s e))) = true)) + (E₀:ℝ)*jump k tag := by
  have h := actual_mean k a s 0 d e (fun X ↦ flag (f X = true))
  rw [add_zero] at h
  rw [← h,← cost_mean k (u := u) tag,← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun A _ ↦ tag_bound k a tag f hf (coarseView k d A s e) s

theorem tagged_risk (a : Layout k m) (tag : Z → ℕ) (d b : ℕ) (f : (PairRows) → Bool)
    (hf : Tagged k a.U tag f) :
    1 - genuineReject k f d b ≤
      outerCoarse k a.U (fun t _ ↦ table k a 0 t) (fun _ ↦ f) d b + (E₀:ℝ)*jump k tag := by
  have he := rotated_reject k f d b
  rw [base_rotated] at he
  rw [← he,add_sub_cancel_left]
  unfold outerCoarse
  simp_rw [Finset.expect_comm (Finset.univ : Finset (PairMasks)) (Finset.univ : Finset (Secret k)),
    Finset.expect_comm (Finset.univ : Finset (PairMasks)) (Finset.univ : Finset (Edge k → Fin (2*b+1)))]
  have hc (α : Type) [Fintype α] [Nonempty α] (G : α → ℝ) (r : ℝ) :
      (𝔼 x, G x) + r = 𝔼 x, (G x + r) := by
    rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  rw [hc]
  apply Finset.expect_le_expect
  intro s _
  rw [hc]
  apply Finset.expect_le_expect
  intro x _
  exact tagged_mean k a tag s d (integerBox k b x) f hf

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
