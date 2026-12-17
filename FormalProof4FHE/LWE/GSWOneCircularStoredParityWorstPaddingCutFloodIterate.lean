import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutFloodGates

/-! # Repeated trials under the actual narrow error distribution -/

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
namespace Mini.Remix.Roll.Wet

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

variable (ρ : Flood)
local notation "wide" => ProbComp.sampleIID (count l) (ρ.sample l)
local notation "thin" => ProbComp.sampleIID (count l) (narrow l)

theorem iterate (h : Room) (j : Edge k) (f : Trial k l) (J : Polynomial ℕ)
    (hf : Cheap k f (J.eval k)) {p τ : ℝ} (hu : p ≤ 1) (ht : 0 ≤ τ)
    (hb : (𝔼 s, charge k ρ h j f p s) + price ρ l ≤ p*τ) (t : ℕ) :
    ∃ F : TrialRow, Fast k F (t*(stepCost (addCost+J)).eval k) ∧ error k h j F ≤ (1-p)^t + τ := by
  induction t with
  | zero =>
    refine ⟨_,zero_fast k _,?_⟩
    rw [pow_zero]
    refine le_trans ?_ (le_add_of_nonneg_right ht)
    unfold error
    conv_rhs => rw [← expectation_const draw (1:ℝ)]
    apply Span.mono_E
    intro x
    unfold flag
    split <;> norm_num
  | succ t ih =>
    obtain ⟨F,hF,hr⟩ := ih
    obtain ⟨c,u,hc⟩ := select k ρ h j f F p
    rw [Nat.succ_mul,add_comm]
    refine ⟨_,fast_replace k h c (cheap_shift k h u hf) hF,hc.trans ?_⟩
    rw [pow_succ]
    linarith only [hb,mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hu)]

theorem amplify (h : Room) (j : Edge k) (f : Trial k l) (J : Polynomial ℕ)
    (hf : Cheap k f (J.eval k)) {p τ : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (ht : 0 ≤ τ)
    (hb : (𝔼 s, charge k ρ h j f p s) + price ρ l ≤ p*τ) (a : ℕ) (ha : 1 ≤ (a:ℝ)*p) :
    ∃ F : TrialRow, Fast k F (a*k*(stepCost (addCost+J)).eval k) ∧ error k h j F ≤ (1/2:ℝ)^k + τ := by
  obtain ⟨F,hF,hr⟩ := iterate k ρ h j f J hf hu ht hb (a*k)
  rw [pow_mul] at hr
  exact ⟨F,hF,hr.trans (by gcongr; exact ProbeSpan.miss_decay hp hu a ha)⟩

end Mini.Remix.Roll.Wet

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
