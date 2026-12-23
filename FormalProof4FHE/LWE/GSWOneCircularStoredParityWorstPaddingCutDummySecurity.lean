import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutDummySplit

/-! # Fresh GSW security from a single linear prediction against an independent body -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy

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
open Rounded.Adaptive (left right)

def predicts (ρ : Flood) (h : Room) (a b : ℕ) (δ : ℝ) :=
  ∃ (i : Active) (F : Plans), (∀ x, Cheap k (F x) b) ∧
    complementary k h (left k l i) F ∧
    1 ≤ (a:ℝ)*density k (left k l i) F ∧
    test ρ (left k l i) (fun s Y ↦ 𝔼 x, flag (miss k h (left k l i) F s Y x)) ≤ δ

theorem circular_of_prediction (ρ : Flood) (hl : Hard dimension) (A J : Polynomial ℕ)
    (δ : ℕ → ℝ) (hn : ∀ i, 0 ≤ δ i) (hd : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (ht : ∀ᶠ i in atTop, ∀ h : LayoutFit i (atRoot i) (publicSamples i),
      predicts i ρ h (A.eval i) (J.eval i) (δ i)) : Circular := by
  apply circular_of_sharing ρ hl A J δ hn hd
  filter_upwards [ht] with t hu
  intro h
  obtain ⟨i,F,hf,hc,ha,hr⟩ := hu h
  refine ⟨i,F,hf,by rw [density_eq]; exact ha,?_⟩
  rw [← risk_eq t ρ h _ F hc] at hr
  linarith only [hr,hn t]

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
