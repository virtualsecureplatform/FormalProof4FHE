import FormalProof4FHE.LWE.GSWOneCircularMaskResponseFactors

/-! # Security from individually efficient mask tests -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.MaskResponse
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

/-! ## The cost on the zero-encryption side -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Y" => Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "O" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "χ" => fresh k

local notation "Pos" => Fin (dimension k)

local notation "Every" => (Finset.univ : Finset (Fin (dimension k)))

local notation "Fee" P:arg => Polynomial.eval k (queryPoly (NativeFixedBody.budget P))

variable (F : Correction.Affine.Body k → ViewObserver k) (T : Finset (Fin (dimension k)))

variable (D : ViewObserver k)

variable {I : Type} [Fintype I]

def Flat (r : ℕ) (B : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (w : I → Y → ℝ) (u : I → Y → Mask → ℝ),
    (∀ i y, ∃ (g : O) (x : Y), Mixture wire g r ∧ u i y = centered k g x) ∧
    (𝔼 y, ∑ i, |w i y|) ≤ B ∧
    ∀ y, centered k D y = ∑ i, w i y • u i y

theorem flat {d r : ℕ} {B : ℝ} (h : Factors k D d r B) :
    Flat k D r B := by
  obtain ⟨I,hI,H,a,w,u,_,hg,hu,hb,hD⟩ := h
  refine ⟨I,hI,w,u,hg,le_trans ?_ hb,hD⟩
  rw [Finset.expect_sum_comm,Finset.expect_sum_comm]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let t : Ks := fun _ ↦ false
  rw [← Fintype.expect_equiv (Equiv.addRight (upperPart k (H i) t))
    (fun y ↦ |w i (y + upperPart k (H i) t)|) (fun y ↦ |w i y|) (fun _ ↦ rfl)]
  exact Finset.expect_le_expect fun y _ ↦ (hu i y t).2

theorem one_test (P : Polynomial ℕ) {d : ℕ} {δ : ℝ}
    (hp : Price k χ d (Fee P) 1 δ) (hδ : 0 ≤ δ) (hd : d ≤ N)
    (p : Pos) (b x : Y) (hg : Mixture wire D (P.eval k)) :
    (𝔼 s, |residual k p D s 0 b x|) ≤ δ := by
  let V := fun _ : Ks ↦ x-b
  let Q := fun _ : Ks ↦ Equiv.addRight (x-b)
  have hx : b + (x-b) = x := by abel
  have he (s : Ks) : V s + b - Q s b = 0 := by
    simp only [V,Q,Equiv.coe_addRight]
    abel
  have h : Local k d 1 D V Q b := by
    refine ⟨Every,by simpa using hd,Unit,inferInstance,by simp,fun _ ↦ (),
      fun _ _ ↦ 0,fun _ _ ↦ 0,fun _ _ ↦ x,?_⟩
    intro s
    simp [Q,hx,V]
  have ha := NativeTag.per_body k P hp hδ p D (NativeTag.onMasks k D hg) V Q b h
  simp only [charge,he] at ha
  simpa only [Q,Equiv.coe_addRight,hx] using ha

theorem linear (p : Pos) (s : Ks) (y : Y)
    (w : I → ℝ) (u : I → Mask → ℝ)
    (he : centered k D y = ∑ i, w i • u i) :
    residual k p D s 0 y y =
      ∑ i, w i * CommonPhase.conditional k p s 0 y (u i) := by
  rw [NativeSketch.residual_eq,he]
  simp only [CommonPhase.conditional,expectation,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,Finset.expect_sum_comm,← Finset.mul_expect,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem per_response (P : Polynomial ℕ) {d : ℕ} {δ : ℝ}
    (hp : Price k χ d (Fee P) 1 δ) (hδ : 0 ≤ δ) (hd : d ≤ N)
    (p : Pos) (y : Y) (w : I → ℝ) (u : I → Mask → ℝ)
    (hg : ∀ i, ∃ (g : O) (x : Y), Mixture wire g (P.eval k) ∧ u i = centered k g x)
    (he : centered k D y = ∑ i, w i • u i) :
    (𝔼 s, charge k p D (fun _ ↦ 0) (fun _ ↦ Equiv.refl _) y s) ≤
      (∑ i, |w i|)*δ := by
  simp only [charge,Equiv.refl_apply,add_sub_cancel_right,linear k D p _ y w u he]
  refine le_trans (Finset.expect_le_expect (fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)) ?_
  rw [Finset.expect_sum_comm,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  obtain ⟨g,x,hm,hu⟩ := hg i
  simp only [hu,abs_mul,← Finset.mul_expect]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  simpa only [NativeSketch.residual_eq,CommonPhase.conditional] using
    one_test k g P hp hδ hd p y x hm

theorem zero (P : Polynomial ℕ) {d : ℕ} {δ B : ℝ}
    (hp : Price k χ d (Fee P) 1 δ) (hδ : 0 ≤ δ) (hd : d ≤ N)
    (h : Flat k D (P.eval k) B) :
    total k D (fun _ ↦ 0) ≤ N * (B*δ) := by
  obtain ⟨I,hI,w,u,hg,hb,he⟩ := h
  refine (NativeSketch.collect k D _ (fun _ ↦ Equiv.refl _)).trans ?_
  have hm (p : Pos) (_ : p ∈ Finset.univ) :
      (𝔼 b, 𝔼 s, charge k p D (fun _ ↦ 0) (fun _ ↦ Equiv.refl _) b s) ≤ B*δ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb hδ)
    rw [Finset.expect_mul]
    exact Finset.expect_le_expect fun y _ ↦
      per_response k D P hp hδ hd p y (fun i ↦ w i y) (fun i ↦ u i y) (fun i ↦ hg i y) (he y)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum hm

end

/-! ## Factoring a test without a bound on its overall size -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "χ" => fresh k
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (fresh k)

local notation "pen" => NativeHints.penalty k

local notation "Every" => (Finset.univ : Finset (Fin (dimension k)))

local notation "Fee" P:arg => Polynomial.eval k (queryPoly (NativeFixedBody.budget P))

variable (F : Correction.Affine.Body k → ViewObserver k) (T : Finset (Fin (dimension k)))

variable (D : ViewObserver k)

variable {I : Type} [Fintype I]

theorem finite (P : Polynomial ℕ) {d : ℕ} {δ B : ℝ}
    (hp : Price k χ d (Fee P) 1 δ) (hδ : 0 ≤ δ) (hd : d ≤ N)
    (h : Factors k D d (P.eval k) B) :
    adv D ≤ pen + N * (B*δ) + N * (B*δ) := by
  refine (LabelledBlock.comparison k D Every).trans ?_
  exact add_le_add (add_le_add le_rfl (CommonPhase.total_bound k D P hp hδ (signed k D h)))
    (zero k D P hp hδ hd (flat k D h))

end

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (fresh k) d

def Factored (d : ℕ → ℕ) (D : ∀ i, ViewObserver i) :=
  ∃ P B : Polynomial ℕ, ∀ᶠ i in atTop,
    Factors i (D i) (d (atRoot i)) (P.eval i) ↑(B.eval i)

theorem security (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (D : ∀ i, ViewObserver i) (hD : Factored d D) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨P,B,hf⟩ := hD
  obtain ⟨δ,hδ,h⟩ := NativeScale.pricing d hd hl (queryPoly (NativeFixedBody.budget P)) 1
  have hb : negligible (fun i ↦ ENNReal.ofReal ((dimension i:ℝ)*(↑(B.eval i)*δ i))) := by
    simpa only [size_eq] using scaled size (scaled B hδ)
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add (negligible_ofReal_add NativeHints.penalty_small hb) hb)
  filter_upwards [h,hf,BlockChance.fits hd] with i hi hu hm
  apply ENNReal.ofReal_le_ofReal
  rw [Polynomial.eval_one] at hi
  exact finite i _ P hi.2 hi.1 hm hu

theorem combined (hl : Hard twoWidths) :
    Operational.Reusable fresh ∧ Operational.Through fresh 14 ∧
      ∀ D : ∀ i, ViewObserver i, Factored twoWidths D →
        negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨hc,hg⟩ := PrecisionGates.twoWidths_family hl
  exact ⟨hc,hg,security twoWidths twoWidths_fits hl⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.MaskResponse
