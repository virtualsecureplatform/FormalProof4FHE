import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSlopeMistake

/-! # Fixing the list of starts before the secret is drawn -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope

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


open Rounded.Adaptive (mistake_nonnegative per_pair)

noncomputable def score (ρ : Flood) (h : Room) (j : Edge k) (m q : ℕ) (f : Family) (C : Offset) :=
  mass k m f - 4*(8*(n:ℝ)^2)*(queries k m q * riskAt k ρ h j f C)

attribute [local irreducible] mass mistake riskAt uniformRate

theorem fix_starts (ρ : Flood) (hk : 1 ≤ k) (h : Room) (j : Edge k) (m q : ℕ)
    (hm : 1 ≤ m) (hc : w*(2*m*(rootFactor k+rootFactor k))+m ≤ tolerance k)
    (f : Family) (C : Offset) (a : ℕ)
    (ha : 1 ≤ (a:ℝ)*(score k ρ h j m q f C - wReal*(1/2:ℝ)^q)) :
    ∃ X, 1 ≤ (a:ℝ)*uniformRate (trial k m q f X).accept ∧
      mistake k ρ h j (trial k m q f X) ≤ uniformRate (trial k m q f X).accept * quota l / 4 := by
  let u := fun X ↦ uniformRate (trial k m q f X).accept
  let b := fun X ↦ mistake k ρ h j (trial k m q f X)
  let d := 4*(8*(n:ℝ)^2)
  have hn : 0 ≤ d := by unfold d; positivity
  obtain ⟨X,_,hx⟩ := Finset.exists_max_image Finset.univ (fun X ↦ u X - d*b X)
    Finset.univ_nonempty
  have ht := Finset.expect_le Finset.univ_nonempty hx
  rw [Finset.expect_sub_distrib,← Finset.mul_expect] at ht
  have hr := mul_le_mul_of_nonneg_left (average_bound k ρ hk h j m q hm hc f C) hn
  have he : 1 ≤ (a:ℝ)*(u X - d*b X) := by
    refine ha.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    apply le_trans _ ht
    unfold u b
    change mass k m f - d*_ - _ ≤ _
    linarith only [hr,acceptance k m q f]
  have hb : 0 ≤ b X := mistake_nonnegative k ρ h j _
  refine ⟨X,he.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg hn hb))
    (Nat.cast_nonneg _)),per_pair (l := l) (by norm_num) ?_⟩
  change d*b X ≤ u X
  by_contra! hneg
  linarith only [he,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg a) (sub_nonpos.mpr hneg.le)]

end Mini.Remix.Roll.Wet.Public.Slope

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
