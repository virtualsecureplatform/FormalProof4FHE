import FormalProof4FHE.LWE.GSWOneCircularRepeatedTestsMoments

/-! # Signed polynomial tests of conditional acceptance -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.RepeatedTests
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open PairPacking (Meets)

open NativeHints (response body upperPart record observeBody)
open NativeFixedBody (uniform)
open NativeSketch (centered total deviation)
open NativeTag (OnMasks Local)
open NativeBlock (Price)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (gadgetBlock levelRow)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open LabelledBlock (gap)
open PairCertificates (Fractional tail)
open LocalChanges (Bound)
open PairMass (rounds)
open IntervalBits (band)
open PrecisionGates (twoWidths twoWidths_fits)
open FreshCertificates (same detail)
open RareShift (diff)

open NativeHints (address internal)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (signal_product at_level product)
open NativeSketch (charge residual)
open LabelledBlock (phase translate)


open NativeHints (expose)
open CommonPhase (Signed Term)


open FreshBlockMean (shift)
open StoredAccess (translated)

/-! ## Signed approximations on the raw stored inputs -/

section

variable {X : Type} {S : Signals X} {a b : ℕ} {D E : X → ProbComp Bool}

variable [Fintype X] {I : Type} [Fintype I]

theorem error (P : ProbComp X) (f : X → ℝ) (g : I → X → ℝ) (w : I → ℝ)
    {δ : ℝ} (h : ∀ x, |f x - ∑ i, w i * g i x| ≤ δ) :
    |expectation P f - ∑ i, w i * expectation P (g i)| ≤ δ := by
  have he : (∑ i, w i * expectation P (g i)) =
      expectation P (fun x ↦ ∑ i, w i * g i x) := by
    simp only [expectation,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
  rw [he,← SquaredBias.expectation_sub]
  conv_rhs => rw [← expectation_const P δ]
  unfold expectation
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  rw [abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (h x) ENNReal.toReal_nonneg

theorem uniform_error [Nonempty X] (f : X → ℝ) (g : I → X → ℝ) (w : I → ℝ)
    {δ : ℝ} (h : ∀ x, |f x - ∑ i, w i * g i x| ≤ δ) :
    |(𝔼 x, f x) - ∑ i, w i * 𝔼 x, g i x| ≤ δ := by
  simp only [Finset.mul_expect,← Finset.expect_sum_comm,← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun x _ ↦ h x)

end

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Y" => Correction.Affine.Body k
local notation "O" => ViewObserver k
local notation "adj" => IntervalDepth.observe k (fresh k)
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (fresh k)
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "Noise" => ProbComp.sampleIID (count k) (fresh k)

variable (F : Correction.Affine.Body k → ViewObserver k) (T : Finset (Fin (dimension k)))

variable (D : ViewObserver k)

variable {I : Type} [Fintype I] (H : I → Finset (Fin (dimension k)))

theorem phase_error (G : I → O) (w : I → ℝ)
    {δ : ℝ} (h : ∀ A y, |response k D A y - ∑ i, w i * response k (G i) A y| ≤ δ)
    (v : Ks → Y) :
    |(𝔼 s, adj D s (v s)) - ∑ i, w i * 𝔼 s, adj (G i) s (v s)| ≤ δ := by
  simp only [IntervalDepth.response_eq]
  refine uniform_error _ (fun i s ↦ expectation Noise fun e ↦
    𝔼 A, response k (G i) A (binaryEmbed s ᵥ* A + v s + e)) w fun s ↦ ?_
  refine error Noise _ (fun i e ↦ 𝔼 A, response k (G i) A (binaryEmbed s ᵥ* A + v s + e))
    w fun e ↦ ?_
  exact uniform_error _ (fun i A ↦ response k (G i) A (binaryEmbed s ᵥ* A + v s + e))
    w fun A ↦ h _ _

theorem combined_bound (G : I → O) (w : I → ℝ)
    {δ ε : ℝ} (h : ∀ A y, |response k D A y - ∑ i, w i * response k (G i) A y| ≤ δ)
    (hu : ∀ i, adv (G i) ≤ ε) :
    adv D ≤ (∑ i, |w i|) * ε + (δ + δ) := by
  let m (U : O) (v : Ks → Y) := 𝔼 s, adj U s (v s)
  let Z : Ks → Y := fun _ ↦ 0
  have he (U : O) : adv U = |m U sig - m U Z| := by
    rw [FreshBlockMean.original,FreshBlockMean.profile]
    simp only [FreshBlockMean.test,add_zero,Finset.expect_sub_distrib,m,Z]
  have hb : |(∑ i, w i * m (G i) sig) - (∑ i, w i * m (G i) Z)| ≤ (∑ i, |w i|)*ε := by
    rw [← Finset.sum_sub_distrib,Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [← mul_sub,abs_mul,← he]
    exact mul_le_mul_of_nonneg_left (hu i) (abs_nonneg _)
  rw [he]
  have hr := phase_error k D G w h sig
  have hz := phase_error k D G w h Z
  unfold m at *
  rw [abs_le] at hr hz hb ⊢
  constructor <;> linarith

end

/-! ## Security from approximating the original decision by repeated tests -/

section

variable (k : ℕ)
local notation "O" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "SetK" => Finset (Fin (dimension k))
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (fresh k)

variable (F : Correction.Affine.Body k → ViewObserver k) (T : Finset (Fin (dimension k)))

variable (D : ViewObserver k)

variable {I : Type} [Fintype I] (H : I → Finset (Fin (dimension k)))

def Approx (d p t : ℕ) (B δ : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (H : I → SetK) (G : I → O) (w : I → ℝ) (j : I → ℕ),
    (∀ i, d ≤ (H i).card) ∧ (∀ i, Mixture wire (G i) p) ∧
    (∀ i, j i ≤ t) ∧ (∑ i, |w i|) ≤ B ∧
    ∀ A y, |response k D A y - ∑ i, w i * mean k (H i) (G i) A y ^ j i| ≤ δ

theorem finite {d p t : ℕ} {B δ ε : ℝ} (h : Approx k D d p t B δ)
    (hu : Moments k d p t ε) : adv D ≤ B * max ε 0 + (δ + δ) := by
  obtain ⟨I,hI,H,G,w,j,hd,hg,hj,hw,ha⟩ := h
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_right hw (le_max_right _ _)) _)
  refine combined_bound k D (fun i ↦ trial k (H i) (G i) (j i)) w ?_
    (fun i ↦ (hu _ (hg i) _ (hd i) _ (hj i)).trans (le_max_left _ _))
  simpa only [at_mask] using ha

end

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (fresh k) d

theorem security (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P J B : Polynomial ℕ) (D : ∀ i, ViewObserver i) {δ : ℕ → ℝ}
    (hδ : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (hD : ∀ᶠ i in atTop,
      Approx i (D i) (d (atRoot i)) (P.eval i) (J.eval i) ↑(B.eval i) (δ i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨ε,hε,h⟩ := RepeatedTests.uniform d hd hl P J
  have he : negligible (fun i ↦ ENNReal.ofReal (max (ε i) 0)) := by
    simpa only [ENNReal.ofReal_max,ENNReal.ofReal_zero,max_eq_left zero_le] using hε
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add (scaled B he) (negligible_ofReal_add hδ hδ))
  filter_upwards [h,hD] with i hi hu
  exact ENNReal.ofReal_le_ofReal (finite i _ hu hi)

end

end FormalProof4FHE.LWE.GSWOneCircular.RepeatedTests
