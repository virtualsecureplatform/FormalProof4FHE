import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutFormRisk

/-! # Choosing a line of quadratic forms with a common offset -/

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

noncomputable def factor (l a : ℕ) :=
  4*(8*(dimension l:ℝ)^2)*queries k (4*a+1) k

def good (ρ : Flood) (h : Room) (a b : ℕ) :=
  ∃ (F : Trials) (C : Offset), (∀ B, Cheap k (F B) b) ∧
    1 ≤ (a:ℝ)*(frequency k F - factor k l a * risk k ρ h F C)

theorem choose_line (ρ : Flood) (h : Room) (a b : ℕ) (hg : good k ρ h a b) :
    Gates.average k ρ h a b := by
  obtain ⟨F,C,hf,he⟩ := hg
  obtain ⟨i⟩ := active k h
  let g := fun B ↦ (a:ℝ)*(Gates.mean k (F ∘ line k i B) -
    factor k l a * riskAt k ρ h i.val (F ∘ line k i B) (base k h C B))
  obtain ⟨B,_,hb⟩ := Finset.exists_max_image Finset.univ g Finset.univ_nonempty
  have hh := Finset.expect_le Finset.univ_nonempty hb
  unfold g at hh
  rw [← Finset.mul_expect,Finset.expect_sub_distrib,← Finset.mul_expect,frequency_eq,risk_eq] at hh
  refine ⟨i,F ∘ line k i B,base k h C B,fun z ↦ hf _,?_⟩
  simpa only [factor,mul_assoc] using he.trans hh

theorem circular_of_forms (ρ : Flood) (hl : Hard dimension) (A J : Polynomial ℕ)
    (ht : ∀ᶠ i in atTop, ∀ h : LayoutFit i (atRoot i) (publicSamples i),
      good i ρ h (A.eval i) (J.eval i)) : Circular := by
  apply Gates.circular_of_average ρ hl A J
  exact ht.mono (fun i hi h ↦ choose_line i ρ h _ _ (hi h))

end Mini.Remix.Roll.Wet.Public.Slope.Form

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
