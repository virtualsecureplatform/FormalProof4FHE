import FormalProof4FHE.LWE.GSWOneCircularResponseCoverLists

/-! # Security with an average deficit at uniform responses -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.ResponseCover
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

open CommonPhase (Signed Term)

/-! ## Charging only the deficit at a uniform secret and response -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Y" => Correction.Affine.Body k
local notation "O" => ViewObserver k
local notation "χ" => fresh k

local notation "Pos" => Fin (dimension k)

local notation "Fee" P:arg => Polynomial.eval k (queryPoly (NativeFixedBody.budget P))

variable (F : Correction.Affine.Body k → ViewObserver k) (T : Finset (Fin (dimension k)))

local notation "ViewK" => StoredParity.Circuit.View k

local notation "C" => phase k Finset.univ
variable (D : ViewObserver k)

variable {I : Type} [Fintype I]
  (H : I → Finset (Fin (dimension k))) (Wgt : I → Correction.Affine.Body k → ℝ)
  (A : I → Correction.Affine.Body k → Bits (dimension k) → Prop)

theorem unit (p : Pos) (s : Ks) (b : Y) :
    charge k p D C (fun _ ↦ Equiv.refl _) b s ≤ 1 := by
  have h (μ : ProbComp ViewK) (f : O) : score μ f ∈ Set.Icc (0:ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg,ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one⟩
  simp only [charge,NativeSketch.residual,Equiv.refl_apply,NativeFixedBody.fixed,
    observeBody,← NativeFixedBody.ideal_eq k p b b D]
  exact abs_sub_le_iff.mpr ⟨by
    apply (sub_le_self _ (h _ _).1).trans (h _ _).2,by
    apply (sub_le_self _ (h _ _).1).trans (h _ _).2⟩

noncomputable def piece (i : I) (s : Ks) (y : Y) :=
  share k H Wgt A s y i • centered k D y

theorem split (p : Pos) (s : Ks) (b : Y) :
    charge k p D C (fun _ ↦ Equiv.refl _) b s ≤ deficit k H Wgt A s b +
      ∑ i, |CommonPhase.measure k p s b (piece k D H Wgt A i s b)| := by
  have hd : 0 ≤ deficit k H Wgt A s b := le_max_right _ _
  have hu := unit k D p s b
  rw [← CommonPhase.measured] at hu ⊢
  have eq : ∑ i, CommonPhase.measure k p s b (piece k D H Wgt A i s b) =
      (∑ i, share k H Wgt A s b i) * CommonPhase.measure k p s b (centered k D b) := by
    simp only [piece,CommonPhase.factor,Finset.sum_mul]
  refine le_trans ?_ (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
  rw [eq]
  let value := CommonPhase.measure k p s b (centered k D b)
  let a := ∑ i, share k H Wgt A s b i
  have hz : value = deficit k H Wgt A s b * value + a * value := by
    rw [← balance]
    unfold a
    ring
  calc
    |value| = |deficit k H Wgt A s b * value + a * value| := congrArg abs hz
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add
      (by rw [abs_mul,abs_of_nonneg hd]; exact mul_le_of_le_one_right hd hu) le_rfl)

def Good (d m : ℕ) (B η : ℝ) :=
  (∀ i, d ≤ (H i).card) ∧ (∀ i b, 0 ≤ Wgt i b) ∧
    (𝔼 b, ∑ i, Wgt i b) ≤ B ∧ (𝔼 b, 𝔼 s, deficit k H Wgt A s b) ≤ η ∧
    ∀ i b, ListAt k (H i) D m b (A i b)

theorem pivot (P : Polynomial ℕ) {d m : ℕ} {δ B η : ℝ}
    (hp : Price k χ d (Fee P) m δ) (hδ : 0 ≤ δ)
    (hD : OnMasks k D (P.eval k)) (h : Good k D H Wgt A d m B η) (p : Pos) :
    (𝔼 b, 𝔼 s, charge k p D C (fun _ ↦ Equiv.refl _) b s) ≤ η+B*δ := by
  obtain ⟨hd,hw,hb,he,ha⟩ := h
  refine (Finset.expect_le_expect fun b _ ↦ Finset.expect_le_expect fun s _ ↦
    split k D H Wgt A p s b).trans ?_
  simp only [Finset.expect_add_distrib,Finset.expect_sum_comm]
  refine add_le_add he ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb hδ)
  rw [Finset.expect_sum_comm,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ CommonPhase.component k (H i) P hp hδ (hd i)
    p (Wgt i) (piece k D H Wgt A i) ?_
  intro b
  exact term k (H i) D hD (ha i b) _
    (fun s ↦ bound k H Wgt A hw s b i) (fun s ↦ active k H Wgt A s b i)

theorem total_le (P : Polynomial ℕ) {d m : ℕ} {δ B η : ℝ}
    (hp : Price k χ d (Fee P) m δ) (hδ : 0 ≤ δ)
    (hD : OnMasks k D (P.eval k)) (h : Good k D H Wgt A d m B η) :
    total k D C ≤ N * (η+B*δ) := by
  refine (NativeSketch.collect k D C (fun _ ↦ Equiv.refl _)).trans ?_
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun p _ ↦ pivot k D H Wgt A P hp hδ hD h p)

end

/-! ## Security from weighted coverage at uniform responses -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Y" => Correction.Affine.Body k
local notation "SetK" => Finset (Fin (dimension k))
local notation "χ" => fresh k
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (fresh k)

local notation "pen" => NativeHints.penalty k

local notation "Every" => (Finset.univ : Finset (Fin (dimension k)))

local notation "Fee" P:arg => Polynomial.eval k (queryPoly (NativeFixedBody.budget P))

variable (F : Correction.Affine.Body k → ViewObserver k) (T : Finset (Fin (dimension k)))

variable (D : ViewObserver k)

variable {I : Type} [Fintype I]
  (H : I → Finset (Fin (dimension k))) (Wgt : I → Correction.Affine.Body k → ℝ)
  (A : I → Correction.Affine.Body k → Bits (dimension k) → Prop)

def Covered (d m : ℕ) (B η : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (H : I → SetK) (w : I → Y → ℝ) (a : I → Y → Ks → Prop),
    Good k D H w a d m B η

theorem finite (P : Polynomial ℕ) {d m : ℕ} {δ B η : ℝ}
    (hp : Price k χ d (Fee P) (m+1) δ) (hδ : 0 ≤ δ) (hd : d ≤ N)
    (hD : OnMasks k D (P.eval k)) (h : Covered k D d m B η) :
    adv D ≤ pen + N * (η+B*δ) + N * δ := by
  obtain ⟨I,hI,H,w,a,h⟩ := h
  have hm : Price k χ d (Fee P) m δ :=
    fun e b L _ hL ↦ hp e b L (hL.trans (Nat.le_succ _))
  refine (LabelledBlock.comparison k D Every).trans ?_
  exact add_le_add (add_le_add le_rfl (total_le k D H w a P hm hδ hD h))
    (NativeTag.mean k P hp hδ D hD _ _ (CommonPhase.zero k D hd (by omega)))

end

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (fresh k) d

theorem security (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P J B : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hD : ∀ᶠ i in atTop, OnMasks i (D i) (P.eval i))
    {η : ℕ → ℝ} (hη : negligible (fun i ↦ ENNReal.ofReal (η i)))
    (hf : ∀ᶠ i in atTop, Covered i (D i) (d (atRoot i)) (J.eval i) ↑(B.eval i) (η i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨δ,hδ,h⟩ := NativeScale.pricing d hd hl (queryPoly (NativeFixedBody.budget P)) (J+1)
  have he : negligible (fun i ↦ ENNReal.ofReal ((dimension i:ℝ)*δ i)) := by
    simpa only [size_eq] using scaled size hδ
  have hb : negligible (fun i ↦ ENNReal.ofReal ((dimension i:ℝ)*(η i+↑(B.eval i)*δ i))) := by
    simpa only [size_eq] using scaled size (negligible_ofReal_add hη (scaled B hδ))
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add (negligible_ofReal_add NativeHints.penalty_small hb) he)
  filter_upwards [h,hD,hf,BlockChance.fits hd] with i hi hu hv hm
  apply ENNReal.ofReal_le_ofReal
  exact finite i _ P (by simpa only [Polynomial.eval_add,Polynomial.eval_one] using hi.2)
    hi.1 hm hu hv

def Admissible (d : ℕ → ℕ) (D : ∀ i, ViewObserver i) :=
  ∃ (J B : Polynomial ℕ) (η : ℕ → ℝ), negligible (fun i ↦ ENNReal.ofReal (η i)) ∧
    ∀ᶠ i in atTop, Covered i (D i) (d (atRoot i)) (J.eval i) ↑(B.eval i) (η i)

theorem original (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P) (h : Admissible d D) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨J,B,η,hη,h⟩ := h
  exact security d hd hl P J B D (Eventually.of_forall fun i ↦ NativeTag.onMasks i _ (hD i)) hη h

theorem combined (hl : Hard twoWidths) :
    Operational.Reusable fresh ∧ Operational.Through fresh 14 ∧
      ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P → Admissible twoWidths D →
        negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨hc,hg⟩ := PrecisionGates.twoWidths_family hl
  exact ⟨hc,hg,original twoWidths twoWidths_fits hl⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.ResponseCover
