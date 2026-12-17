import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRetryGates

/-! # Repeated trials with bounded risk and circuit cost -/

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
namespace Mini.Remix.Roll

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


theorem zero_fast (a : ℕ) : Fast k (l := l) (fun _ ↦ 0) a := by
  intro g _ d
  exact (Builds.constant raw _).budget (Nat.zero_le _)

theorem iterate (h : Room) (j : Edge k) (f : Trial k l) (J : Polynomial ℕ)
    (hf : Cheap k f (J.eval k)) {p τ : ℝ} (hu : p ≤ 1) (ht : 0 ≤ τ)
    (hb : (𝔼 s, penalty k h j f p s) + mixPrice l ≤ p*τ) (t : ℕ) :
    ∃ F : TrialRow, Fast k F (t*(stepCost J).eval k) ∧ risk k h j F ≤ (1-p)^t + τ := by
  induction t with
  | zero =>
    refine ⟨_,zero_fast k _,?_⟩
    rw [pow_zero]
    refine le_trans ?_ (le_add_of_nonneg_right ht)
    unfold risk
    apply Finset.expect_le Finset.univ_nonempty
    intro s _
    apply Finset.expect_le Finset.univ_nonempty
    intro A _
    unfold flag
    split <;> norm_num
  | succ t ih =>
    obtain ⟨F,hF,hr⟩ := ih
    obtain ⟨c,hc⟩ := retry_step k h j f F p
    rw [Nat.succ_mul,add_comm]
    refine ⟨_,fast_replace k h c hf hF,hc.trans ?_⟩
    rw [pow_succ]
    linarith only [hb,mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hu)]

theorem amplify (h : Room) (j : Edge k) (f : Trial k l) (J : Polynomial ℕ)
    (hf : Cheap k f (J.eval k)) {p τ : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (ht : 0 ≤ τ)
    (hb : (𝔼 s, penalty k h j f p s) + mixPrice l ≤ p*τ) (a : ℕ) (ha : 1 ≤ (a:ℝ)*p) :
    ∃ F : TrialRow, Fast k F (a*k*(stepCost J).eval k) ∧ risk k h j F ≤ (1/2:ℝ)^k + τ := by
  obtain ⟨F,hF,hr⟩ := iterate k h j f J hf hu ht hb (a*k)
  rw [pow_mul] at hr
  exact ⟨F,hF,hr.trans (by gcongr; exact ProbeSpan.miss_decay hp hu a ha)⟩

end Mini.Remix.Roll

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
