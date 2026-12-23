import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutDualBodyRate

/-! # Fresh GSW security from a total predictor on two independent secrets -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual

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

local notation "Rows" => (Fin (dimension l) → T) → Batch l → Equation k

noncomputable def error (h : Room) (o : Fin n) (F : Rows) :=
  𝔼 s, expectation wide (fun e ↦ 𝔼 x, 𝔼 t, 𝔼 A, expectation wide (fun u ↦
    flag (Cell.Tag.mistake k h o F (clear o s) A
      (observation (clear o s) A e).2 (observation (clear o t) A u).2 x)))

theorem error_eq (h : Room) (o : Fin n) (F : Rows) :
    risk k ρ h o (Cell.Tag.build k o F) = error k ρ h o F := by
  simp only [risk,genuine,miss,Cell.Tag.accepts_both,Cell.Tag.restrict,
    error,Cell.Tag.mistake,Cell.Tag.target]
  rfl

def accurate (h : Room) (a : ℕ) :=
  ∃ (i : Active) (F : Rows), (∀ x, Fast k (F x) a) ∧
    8*Form.factor k l 4*error k ρ h (left k l i) F ≤ 1

theorem circular_of_independent_secrets (hl : Hard dimension) (J : Polynomial ℕ)
    (ht : ∀ᶠ i in atTop, ∀ h : LayoutFit i (atRoot i) (publicSamples i),
      accurate i ρ h (J.eval i)) : Circular := by
  apply circular_of_two_bodies ρ hl 2 (Cell.Tag.price J)
  filter_upwards [ht,eventually_ge_atTop 1] with t hu ht'
  intro h
  obtain ⟨i,F,hf,hr⟩ := hu h
  rw [Polynomial.eval_ofNat]
  refine ⟨i,Cell.Tag.build t (left t (atRoot t) i) F,
    fun x ↦ Cell.Tag.compile t ht' h _ F x (hf x),Cell.Tag.split_masks t h _ F,?_,?_⟩
  · rw [Cell.Tag.density_half]
    norm_num
  rw [error_eq,Nat.cast_ofNat,show 2*2 = (4:ℕ) by decide,
    show 4*2 = (8:ℝ) by norm_num]
  exact hr

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
