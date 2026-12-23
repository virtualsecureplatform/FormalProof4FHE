import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSharingGates

/-! # Fixing a base mask for both linear checks -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing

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

open Form (factor)

theorem choose_line (hk : 1 ≤ k) (ρ : Flood) (h : Room) (a : ℕ) (J : Polynomial ℕ)
    (i : Active) (F : Plans) (hf : ∀ x, Cheap k (F x) (J.eval k))
    (he : 1 ≤ (a:ℝ)*(frequency k (left k l i) F - factor k l a *
      (risk k ρ h (left k l i) F + risk k ρ h (left k l i) F))) :
    Gates.average k ρ h a ((price J).eval k) := by
  let g := fun B ↦ (a:ℝ)*(Gates.mean k (family k h i F B) -
    factor k l a * riskAt k ρ h i.val (family k h i F B) (base k i B))
  obtain ⟨B,_,hb⟩ := Finset.exists_max_image Finset.univ g Finset.univ_nonempty
  have hh := Finset.expect_le Finset.univ_nonempty hb
  unfold g at hh
  rw [← Finset.mul_expect,Finset.expect_sub_distrib,← Finset.mul_expect,frequency_eq] at hh
  refine ⟨i,family k h i F B,base k i B,fun z ↦ compile k hk h _ (hf _),?_⟩
  rw [← mul_assoc (4*(8*(n:ℝ)^2))]
  apply he.trans
  apply le_trans _ hh
  have hn : 0 ≤ factor k l a := by unfold Form.factor queries; positivity
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (risk_le k ρ h i F) hn) _) (Nat.cast_nonneg _)

end Mini.Remix.Roll.Wet.Public.Slope.Sharing

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
