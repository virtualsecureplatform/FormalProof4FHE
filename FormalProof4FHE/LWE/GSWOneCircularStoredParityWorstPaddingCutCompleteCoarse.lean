import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutCompleteCarry

/-! # One exceptional set for all high masks and bounded errors -/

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


def highComplete (d : ℕ) (g : (PairRows) → Secret k) (b : ℕ)
    (A : PairMasks) (s : Secret k) :=
  ∀ (B : High) (e : Edge k → ℤ), (∀ j, (e j).natAbs ≤ b) →
    g (coarseView k d (A.1,B) s e) = s

noncomputable def highRisk (d : ℕ) (g : (PairRows) → Secret k) (b : ℕ) :=
  𝔼 A : PairMasks, 𝔼 s : Secret k, flag (¬ highComplete k d g b A s)

theorem coarse_completion (d b : ℕ) (hd : 0 < d) (g : (PairRows) → Secret k)
    (p : Picks k) (A : PairMasks) (ha : allCarry k g p b A)
    (B : PairMasks) (hb : ∀ j, B.1 (p j) = A.1 (p j)) (s : Secret k)
    (hs : ¬carryBorder k (N*d+b) B s) :
    highComplete k d g b B s := by
  intro X e he
  rw [coarse_exact k d b hd (B.1,X) s e he hs]
  exact ha (B.1,X) hb s e he

theorem highRisk_le (d : ℕ) (hd : 0 < d)
    (g : (PairRows) → Secret k) (p : Picks k) (b : ℕ) :
    highRisk k d g b ≤ allCarryRisk k g p b + coarsePenalty k u (N*d+b) := by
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
  unfold highRisk allCarryRisk
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro A _
  rw [← Finset.expect_const (Finset.univ_nonempty (α := Secret k))
    (if allCarry k g p b A then (0:ℝ) else 1),← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  by_cases ha : allCarry k g p b A
  · by_cases hs : carryBorder k r A s
    · simp only [flag,ite_eq_left ha,ite_eq_left hs]
      split <;> norm_num
    have ht := coarse_completion k d b hd g p A ha A (fun _ ↦ rfl) s hs
    simp [flag,ha,hs,ht]
  rw [ite_eq_right ha]
  unfold flag
  split <;> split <;> norm_num

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
