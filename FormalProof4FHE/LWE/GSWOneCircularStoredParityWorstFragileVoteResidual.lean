import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileVoteGenuine

/-! # The remaining genuine inputs under correlated product substitutions -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (verify verified)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "PP" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable {r : ℕ → ℕ} (e : LayoutAt r k)


local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g PP
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled point_mix signed_prod SignedCost)

open Correction.Affine.Digits
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
local notation "j₀" => Swap.first k

local notation "Idx" => Fin (prime k ^ 2)

local notation "D" => depth k
local notation "Out" => Bits (N - D)
variable (E : LayoutAt depth k)
local notation "joinE" => Restriction.join E Bool

local notation "read" => unpack g PP
local notation "W" => width k
local notation "Pair" => Triangle.Index (depth k)
local notation "Z" => Orbit.Pivots (modulus k) (depth k)
local notation "spread" => Orbit.spread E g PP
local notation "extract" => Orbit.extract E g PP (Orbit.levels k)

variable (p : ℕ)

theorem weak_count (s : Secret k) (X : Batch k) (h : ¬trialStrong k f p s X) (i : Idx) :
    (D:ℝ) - Real.sqrt ((D:ℝ) * ((k:ℝ)+1)) <
      2 * (frail k (grid k i) p s (fun t ↦ f (trial k i (save X) s t))).card := by
  have hh := lt_of_not_ge (show ¬room k
    (frail k (grid k i) p s (fun t ↦ f (trial k i (save X) s t))).card from
    fun hr ↦ h ⟨i,hr⟩)
  linarith

theorem weak_error {α : Type} [Fintype α] [Nonempty α] (s : Secret k) (u : α → Secret k)
    (i : Fin D) (h : i ∈ frail k E p s u) :
    (k:ℝ)^p - 1 < 2 * (k:ℝ)^p *
      (𝔼 x, if s (E (.inl i)) ≠ u x (E (.inl i)) then (1:ℝ) else 0) := by
  have he (b c : Bool) : agreesSign b c = 1 - 2*(if b ≠ c then (1:ℝ) else 0) := by
    cases b <;> cases c <;> norm_num [agreesSign]
  have hh := (Finset.mem_filter.mp h).2
  simp only [he,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty,
    ← Finset.mul_expect] at hh
  linarith

noncomputable def trialResidual :=
  mass k (fun s X ↦ f (save X) = s ∧ ¬ trialStrong k f p (f (save X)) X)

theorem trial_bounds :
    trialResidual k f p ≤ wins k f ∧
    wins k f ≤ trialResidual k f p + mass k (trialStrong k f p) := by
  rw [mean_score,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    trialResidual,mass,mass,← Finset.expect_add_distrib]
  constructor <;> apply Finset.expect_le_expect <;> intro s _ <;>
    rw [score,chance,← RandomCheck.indicator,expectation_map]
  · apply Span.mono_E
    intro X
    by_cases h : f (save X) = s <;> simp [h]
    split <;> norm_num
  rw [← expectation_add]
  apply Span.mono_E
  intro X
  by_cases h : f (save X) = s <;> by_cases ht : trialStrong k f p s X <;> simp [h,ht]

theorem circular_iff_trials (hl : Hard depth) (p : ℕ) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j), (∀ j, Fits j (F j) (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (trialResidual j (F j) p)) := by
  rw [circular_iff_oneWay (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension depth_le hl)]
  constructor
  · intro hw B F hf
    exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (trial_bounds j _ p).1) (hw B F hf)
  intro hh B F hf
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (trial_bounds j _ p).2)
    (negligible_ofReal_add (hh B F hf) (trial_strong_secure hl p B F hf))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
