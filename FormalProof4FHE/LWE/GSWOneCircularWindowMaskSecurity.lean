import FormalProof4FHE.LWE.GSWOneCircularWindowMaskMeans

/-! # The fresh GSW game with summaries of several mask digits -/

open Matrix Filter
open scoped BigOperators Classical FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.WindowMask

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open GSWMixedStoredView
open StoredParity.Circuit (Circular)
open PrecisionGates (twoWidths twoWidths_fits)
open PairBalance (test)
open IntervalBits (bitAt frame mass)
open DigitSlice (maskAt coefficient avg layer line)
open CarryWindow (Digit Words value half Anti Fits)
open HiddenEntries (Affected)

/-! ## The complete fresh key under a mean bound for each relevant digit -/

section

open BitPlane (Covers charge mean decay)
open NativeHints (observeBody penalty body erase_lower)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open NativeBlock (Price)

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Cols" => Fin (count k)

local notation "set" => Finset (Fin (dimension k))

local notation "W" => width k

local notation "Fun" => HelperEntropy.Observation k → ℝ

variable {g : ℕ}

local notation "wire" => StoredParity.Circuit.wires k
local notation "pay" => DigitSlice.bill k
local notation "high" => NativeHints.upperPart k
local notation "adj" => NativeHints.observeBody k
local notation "PriceAt" P:arg d:arg ε:arg =>
  Price k (fresh k) d (Polynomial.eval k (queryPoly P)) 1 ε

theorem cell {T : set} {F : Fun} {h : ℕ} (hr : Bounded k T F h) (c : Cols) (l : ℕ) :
    ∃ a : Ks → ℝ, (𝔼 s, a s) ≤ (1/2:ℝ)^h ∧ ∀ s, 0 ≤ a s ∧
      ∀ hl : l < W, Affected k T c ⟨l,hl⟩ → ∀ v, |coefficient k F s c l v| ≤ a s := by
  by_cases hu : ∃ hl : l < W, Affected k T c ⟨l,hl⟩
  · obtain ⟨hl,ht⟩ := hu
    choose v _ hv using fun s ↦ Finset.exists_max_image Finset.univ
      (fun x ↦ |coefficient k F s c l x|) Finset.univ_nonempty
    exact ⟨_,hr c ⟨l,hl⟩ ht v,fun s ↦ ⟨abs_nonneg _,fun _ _ x ↦ hv s x (Finset.mem_univ _)⟩⟩
  exact ⟨fun _ ↦ 0,by simp,fun _ ↦
    ⟨le_rfl,fun hl ht ↦ (hu ⟨hl,ht⟩).elim⟩⟩

theorem collect {T : set} {F : Fun} {h : ℕ} (hr : Bounded k T F h) :
    ∃ b, Covers k T F b ∧ (𝔼 s, ∑ c, pay b s c) ≤ charge k h := by
  choose b hb ht using cell k hr
  refine ⟨b,ht,?_⟩
  rw [Finset.expect_sum_comm]
  have he (c : Cols) : (𝔼 s, pay b s c) ≤ 2 * ((W:ℝ)*(1/2:ℝ)^h) := by
    unfold DigitSlice.bill
    rw [← Finset.mul_expect,Finset.expect_sum_comm]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.range W) (fun l _ ↦ hb c l)
  simpa only [charge,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun c _ ↦ he c)

theorem finite (P : Polynomial ℕ) {d h : ℕ} {δ : ℝ} (hp : PriceAt P d δ)
    (hδ : 0 ≤ δ) {D : offer} (hd : Mixture wire D (P.eval k))
    {T : set} (ht : d ≤ T.card) (hr : Bounded k T (test k D) h) :
    ReadFilter.gap k D ≤ penalty k + charge k h + (δ + δ) := by
  obtain ⟨b,hb,he⟩ := collect k hr
  refine le_trans ?_ (add_le_add (add_le_add le_rfl he) (OmissionTests.baseline k P hp hδ ht hd))
  rw [← Finset.expect_const Finset.univ_nonempty (penalty k) (ι := Ks),
    ← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  refine (abs_sub_le _ (adj D s (body k T s)) _).trans (add_le_add ?_ le_rfl)
  exact (abs_sub_le _ (adj D s (body k T s + high T s)) _).trans
    (add_le_add (erase_lower k D T s) (mean k hb s _))

end

section

theorem uniform (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i) (hl : Hard dims)
    (P : Polynomial ℕ) (u : ℕ → ℕ) (hu : negligible (fun i ↦ ENNReal.ofReal ((1/2:ℝ)^(u i)))) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ D : ViewObserver i, Mixture (StoredParity.Circuit.wires i) D (P.eval i) →
        ∀ T : Finset (Fin (dimension i)), dims (atRoot i) ≤ T.card →
          Bounded i T (test i D) (u i) → ReadFilter.gap i D ≤ ε i := by
  obtain ⟨δ,hδ,hp⟩ := NativeScale.pricing dims hd hl (queryPoly P) 1
  refine ⟨_,negligible_ofReal_add (negligible_ofReal_add NativeHints.penalty_small
    (decay u hu)) (negligible_ofReal_add hδ hδ),?_⟩
  filter_upwards [hp] with i hp'
  rw [Polynomial.eval_one] at hp'
  exact fun _ hD _ ht hr ↦ finite i P hp'.2 hp'.1 hD ht hr

theorem family (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i) (hl : Hard dims)
    (P : Polynomial ℕ) (u : ℕ → ℕ) (hu : negligible (fun i ↦ ENNReal.ofReal ((1/2:ℝ)^(u i))))
    (D : ∀ i, ViewObserver i) (hD : Small D P)
    (hc : ∀ᶠ i in atTop, ∃ T : Finset (Fin (dimension i)), dims (atRoot i) ≤ T.card ∧
      Bounded i T (test i (D i)) (u i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  obtain ⟨ε,he,hε⟩ := uniform dims hd hl P u hu
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [hε,hc] with i hi hi'
  obtain ⟨T,ht,hr⟩ := hi'
  exact ENNReal.ofReal_le_ofReal ((ReadFilter.advantage_le i _).trans (hi _ (hD i) _ ht hr))

end

end

/-! ## Fresh GSW security with windows ending at the affected positions -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k

local notation "set" => Finset (Fin (dimension k))

variable {g : ℕ}

/-- Each affected bit can use its own window. All responses and every
mask bit outside the window may be used together with the summary. -/
def Encodings (T : set) (D : offer) (h : ℕ) :=
  ∀ c t, Affected k T c t →
    ∃ l g, l+g = t.val ∧ Encoded k (test k D) c l g h

/-- The code need only exist with high probability over the uniform mask.
It may depend on every fixed bit outside the window. -/
def Typical (T : set) (D : offer) (h : ℕ) :=
  ∀ c t, Affected k T c t →
    ∃ l g, l+g = t.val ∧ failure k (test k D) c l g (h+1) ≤ (1/2:ℝ)^(h+1)

theorem via_code {T : set} {D : offer} {h : ℕ} (he : Encodings k T D h) :
    Bounded k T (test k D) h := by
  intro c t ht
  obtain ⟨l,g,hl,hc⟩ := he c t ht
  rw [← hl]
  exact exact_mean k (DigitSlice.unit k D) (hl.trans_lt t.isLt) hc

theorem via_typical {T : set} {D : offer} {h : ℕ} (he : Typical k T D h) :
    Bounded k T (test k D) h := by
  intro c t ht
  obtain ⟨l,g,hl,hc⟩ := he c t ht
  rw [← hl]
  exact usual_mean k (DigitSlice.unit k D) (hl.trans_lt t.isLt) hc

end

section

variable (hl : Hard twoWidths) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P)
include hl hD

theorem summary (hc : ∀ᶠ i in atTop, ∃ T : Finset (Fin (dimension i)),
    twoWidths (atRoot i) ≤ T.card ∧ Encodings i T (D i) (IntervalBits.band i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply family twoWidths twoWidths_fits hl P _ IntervalBits.decay D hD
  filter_upwards [hc] with i hi
  obtain ⟨T,ht,hr⟩ := hi
  exact ⟨T,ht,via_code i hr⟩

theorem typical (hc : ∀ᶠ i in atTop, ∃ T : Finset (Fin (dimension i)),
    twoWidths (atRoot i) ≤ T.card ∧ Typical i T (D i) (IntervalBits.band i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply family twoWidths twoWidths_fits hl P _ IntervalBits.decay D hD
  filter_upwards [hc] with i hi
  obtain ⟨T,ht,hr⟩ := hi
  exact ⟨T,ht,via_typical i hr⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.WindowMask
