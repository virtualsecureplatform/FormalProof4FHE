import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMotionTransfer

/-! # Necessary mask variation on ordinary helper generators -/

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

theorem ordinary_constraint (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun t ↦ ENNReal.ofReal (ε t)) ∧
      ∀ᶠ t in atTop, ∀ (h : LayoutFit t (atRoot t) (publicSamples t))
        (i : {j : Edge t // live t (atRoot t) j}) (F : Batch (atRoot t) → Equation t),
        Fast t F (J.eval t) →
        1/2 ≤ avg ρ (motion t h i F) + 4*(Public.mistake t ρ h i.val (always t F) + ε t) := by
  obtain ⟨ε,_,hd,hb⟩ := equivalent ρ hl J
  refine ⟨ε,hd,?_⟩
  filter_upwards [eventually_ge_atTop 1,hb] with t ht hu
  intro h i F hf
  linarith only [(abs_le.mp (hu h i F hf)).1,necessary t ρ ht h i F]

theorem fixed_bound (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun t ↦ ENNReal.ofReal (ε t)) ∧
      ∀ᶠ t in atTop, ∀ (h : LayoutFit t (atRoot t) (publicSamples t))
        (i : {j : Edge t // live t (atRoot t) j}) (F : Batch (atRoot t) → Equation t),
        Fast t F (J.eval t) → fixedMask t h F →
        1/8 - ε t ≤ Public.mistake t ρ h i.val (always t F) := by
  obtain ⟨ε,hd,hb⟩ := ordinary_constraint ρ hl J
  refine ⟨ε,hd,?_⟩
  filter_upwards [eventually_ge_atTop 1,hb] with t ht hu
  intro h i F hf hg
  have hh := hu h i F hf
  rw [fixed_zero t ρ ht h i F hg] at hh
  linarith only [hh]

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Motion

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
