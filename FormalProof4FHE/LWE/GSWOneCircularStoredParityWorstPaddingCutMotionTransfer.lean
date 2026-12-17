import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMotionReverse

/-! # Two-sided transfer between ordinary and planted prediction errors -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
open Disclosure.Selective.Counts (radixSize)
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "w" => (width k - cutoff k)
local notation "ww" => (w+w)
local notation "r₀" => publicSamples k
local notation "Tbl" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "mag" => LatticeCrypto.centeredRepr
open TFHE.NoiseBounds
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Motion

variable {l : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "vec" => Recycle.Vec (modulus l) (dimension l)
local notation "Tape" => Recycle.Coins (count l) (count l)
local notation "Room" => LayoutFit k l (publicSamples k)
local notation "Err" => Fin (count l) → R
local notation "TrialRow" => Batch l → Equation k
local notation "E₀" => Fintype.card (Edge k)


local notation "Family" => T → Trial k l
local notation "Offset" => Secret l → Batch l → T
local notation "starts" m:arg q:arg => Fin (m*q) → T
local notation "wReal" => ((w:ℕ):ℝ)


local notation "Active" => {j : Edge k // live k l j}
local notation "Vec" => Fin (dimension l) → T
local notation "Plans" => (Fin (dimension l) → T) → Trial k l
open Rounded
open Rounded.Adaptive (left right)

variable (ρ : Flood)
local notation "wide" => ProbComp.sampleIID (count l) (ρ.sample l)

open Rounded.Adaptive (reroute move)

local notation "Event" => Secret l → (Err) → Secret l → (Err) → Pad l → ℝ

theorem back (hk : 1 ≤ k) (h : Room) (i : Active)
    {F : TrialRow} {J : Polynomial ℕ} (hf : Fast k F (J.eval k))
    {δ : ℝ} (hd : close ρ l ((Interpolation.price J).eval k+1) δ) :
    avg ρ (branch k h i F) ≤ Public.mistake k ρ h i.val (always k F) + δ := by
  unfold Public.mistake rate avg
  rw [← Finset.expect_const (ι := Secret l) Finset.univ_nonempty δ,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  rw [← exchange,← expectation_const wide δ,← expectation_add]
  apply Span.mono_E
  intro e
  exact backwards k ρ hk h i s e hf hd

theorem equivalent (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, (∀ t, 0 ≤ ε t) ∧ negligible (fun t ↦ ENNReal.ofReal (ε t)) ∧
      ∀ᶠ t in atTop, ∀ (h : LayoutFit t (atRoot t) (publicSamples t))
        (i : {j : Edge t // live t (atRoot t) j}) (F : Batch (atRoot t) → Equation t),
        Fast t F (J.eval t) →
        |Public.mistake t ρ h i.val (always t F) -
          (avg ρ (lowerError t h i F) + avg ρ (upperError t h i F))/2| ≤ ε t := by
  obtain ⟨ε,hn,hd,hb⟩ := hybrid ρ hl (Interpolation.price J+1)
  refine ⟨ε,hn,hd,?_⟩
  filter_upwards [eventually_ge_atTop 1] with t ht
  intro h i F hf
  have hu := hb t h
  rw [Polynomial.eval_add,Polynomial.eval_one] at hu
  have hv : close ρ (atRoot t) ((Interpolation.price J).eval t) (ε t) :=
    fun o f hg ↦ hu o f (hg.budget (Nat.le_succ _))
  rw [← mean_errors,abs_le]
  constructor
  · linarith only [back t ρ ht h i hf hu]
  linarith only [bridge t ρ ht h i hf hv]

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Motion

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
