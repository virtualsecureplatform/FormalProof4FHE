import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutFormAverage

/-! # Fresh GSW security from average-case random quadratic responses -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope.Form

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


open Gates
local notation "Active" => {j : Edge k // live k l j}
local notation "Weights" => {j : Edge k // live k l j} → T
local notation "Trials" => ({j : Edge k // live k l j} → T) → Trial k l
def responds (ρ : Flood) (h : Room) (a b : ℕ) (δ : ℝ) :=
  ∃ (f : Trials) (C : Offset),
    (∀ z, Cheap k (f z) b) ∧ 1 ≤ (a:ℝ)*frequency k f ∧ risk k ρ h f C ≤ δ

theorem circular_of_random_form (ρ : Flood) (hl : Hard dimension) (A J : Polynomial ℕ)
    (δ : ℕ → ℝ) (hn : ∀ i, 0 ≤ δ i) (hd : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (ht : ∀ᶠ i in atTop, ∀ h : LayoutFit i (atRoot i) (publicSamples i),
      responds i ρ h (A.eval i) (J.eval i) (δ i)) : Circular := by
  apply circular_of_forms ρ hl (2*A) J
  filter_upwards [ht,Gates.fee_bound A hn hd] with t hu he
  intro h
  obtain ⟨f,C,hf,ha,hr⟩ := hu h
  rw [Polynomial.eval_mul,Polynomial.eval_ofNat]
  refine ⟨f,C,hf,?_⟩
  have hh : 0 < dimension (atRoot t) := by rw [dim_formula]; positivity
  rw [quota,le_div_iff₀ (by positivity)] at he
  have hb := mul_le_mul_of_nonneg_left hr
    (show 0 ≤ 8*((A.eval t:ℕ):ℝ)*queries t (4*(2*A.eval t)+1) t *
      (8*(dimension (atRoot t):ℝ)^2) by unfold queries; positivity)
  rw [factor,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [he,hb,ha]

end Mini.Remix.Roll.Wet.Public.Slope.Form

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
