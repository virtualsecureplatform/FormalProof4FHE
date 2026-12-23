import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutShortBorder

/-! # A loss bound for deterministic coarse hints -/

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

theorem carry_border_rate (s : Secret k) (r : ℕ) :
    (𝔼 A : PairMasks, flag (carryBorder k r A s)) ≤
      (E₀:ℝ)*(2*r+1)/u + flag (s = fun _ ↦ false) := by
  by_cases hs : s = fun _ ↦ false
  · apply Finset.expect_le Finset.univ_nonempty
    intro A _
    simp only [flag,ite_eq_left hs]
    split <;> linarith [show (0:ℝ) ≤ (E₀:ℝ)*(2*r+1)/u by positivity]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hs
  have ht : s i = true := by simpa using hi
  let F : (PairMasks) → ℝ := fun A ↦ flag (carryBorder k r A s)
  have he (z : ZMod u) : (𝔼 A, F (A + pivotShift k i z)) = 𝔼 A, F A :=
    Fintype.expect_equiv (Equiv.addRight (pivotShift k i z)) _ F (fun _ ↦ rfl)
  have hb : (𝔼 A, 𝔼 z : ZMod u, F (A + pivotShift k i z)) ≤ (E₀:ℝ)*(2*r+1)/u :=
    Finset.expect_le Finset.univ_nonempty (fun A _ ↦ pivot_count k i s ht A r)
  rw [Finset.expect_comm] at hb
  simp only [he,Finset.expect_const Finset.univ_nonempty] at hb
  simpa only [F,flag,ite_eq_right hs,add_zero] using hb

noncomputable def coarseLoss (d : ℕ) (g : ShortRows k u × ShortRows k D → Secret k) (b : ℕ) :=
  𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
    flag (g (coarseView k d A s (integerBox k b x)) ≠ s)

noncomputable def coarsePenalty (u r : ℕ) : ℝ := (E₀:ℝ)*(2*r+1)/u + 1/2^N

theorem coarse_loss_le (d : ℕ) (hd : 0 < d)
    (g : ShortRows k u × ShortRows k D → Secret k) (b : ℕ) :
    coarseLoss k d g b ≤ carryLoss k g b + coarsePenalty k u (N*d+b) := by
  let r := N*d+b
  have hc : (𝔼 A : PairMasks, 𝔼 s : Secret k, flag (carryBorder k r A s)) ≤
      coarsePenalty k u r := by
    rw [Finset.expect_comm]
    refine le_trans (Finset.expect_le_expect (fun s _ ↦ carry_border_rate k (u := u) s r)) ?_
    rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
      Fintype.expect_eq_sum_div_card]
    have hz : (∑ s : Secret k, flag (s = fun _ ↦ false)) = 1 := by
      rw [Finset.sum_eq_single (fun _ ↦ false)]
      · simp [flag]
      · intro s _ hs
        simp [flag,hs]
      simp
    rw [hz]
    simp [Secret,coarsePenalty]
  refine le_trans ?_ (add_le_add le_rfl hc)
  unfold coarseLoss carryLoss
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro A _
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  rw [← Finset.expect_const (Finset.univ_nonempty (α := Edge k → Fin (2*b+1)))
    (flag (carryBorder k r A s)),← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro x _
  by_cases h : carryBorder k r A s
  · simp only [flag,ite_eq_left h]
    split <;> split <;> norm_num
  have he (j : Edge k) : (integerBox k b x j).natAbs ≤ b := by
    unfold integerBox
    have := (x j).isLt
    omega
  rw [coarse_exact k d b hd A s _ he h]
  simp [flag,h]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
