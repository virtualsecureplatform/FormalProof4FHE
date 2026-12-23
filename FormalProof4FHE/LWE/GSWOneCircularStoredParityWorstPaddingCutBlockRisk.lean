import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlockTruncate

/-! # A uniform error bound for every fixed nonzero block secret -/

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


noncomputable def fixedRisk (d : ℕ) (g : (PairRows) → Secret k) (b : ℕ) (s : Secret k) :=
  𝔼 A : PairMasks, flag (∃ (B : High) (e : Edge k → ℤ), (∀ j, (e j).natAbs ≤ b) ∧
    g (coarseView k d (keepRows k (A.1,B)) s (keepError k e)) ≠ s)

theorem fixedRisk_le (d : ℕ) (hd : 0 < d) (g : (PairRows) → Secret k)
    (b : ℕ) (s : Secret k) (hs : supportedSecret k s) (hn : s ≠ fun _ ↦ false) :
    fixedRisk k d g b s ≤ blockRisk k g b + coarsePenalty k u (N*d+b) := by
  have hc := carry_border_rate k (u := u) s (N*d+b)
  rw [show flag (s = fun _ ↦ false) = 0 by simp [flag,hn],add_zero] at hc
  have ht : (𝔼 A : PairMasks, flag (carryBorder k (N*d+b) A s)) ≤
      coarsePenalty k u (N*d+b) :=
    hc.trans (le_add_of_nonneg_right (by positivity))
  refine le_trans ?_ (add_le_add le_rfl ht)
  unfold fixedRisk blockRisk
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro A _
  unfold flag
  split
  · rename_i h
    obtain ⟨B,e,he,hg⟩ := h
    split
    · rename_i ha
      split
      · norm_num
      rename_i hb
      exfalso
      apply hg
      rw [block_coarse_exact k d b hd (A.1,B) s hs e he hb]
      apply ha _ _ _ (keep_confined k _ s hs e)
      · intro j i hj hi
        have hj' : onBlock k j := ⟨lt_of_lt_of_le hj.1 (by change blockHalf k ≤ 2*blockHalf k; omega),hj.2.2⟩
        simp [keepRows,hj',hi]
      intro j
      unfold keepError
      split
      · exact he j
      simp
    split <;> norm_num
  split <;> split <;> norm_num

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
