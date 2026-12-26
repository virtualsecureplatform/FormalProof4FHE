import FormalProof4FHE.LWE.GSWOneCircularNativeSketchLabels

/-! # Nonlinear summaries in addition to all exposed response words -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeSketch
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)

open NativeHints (response observeBody body upperPart)
open NativeFixedBody (test fixed uniform)
open GSWQuadraticPreimageGSW

/-! ## Comparing covered phases with the genuine stored challenge -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Body" => Correction.Affine.Body k
local notation "pub" => publicSamples k

variable (T : Finset (Fin (dimension k)))
local notation "Phase" => Bits (dimension k) → Correction.Affine.Body k
local notation "idealView" => GSWOneCircular.ideal (native k) N pub

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank gadgetBlock)
open NativeHints (reserve translated expose)

theorem ideal_mean (f : ViewObserver k) :
    score idealView f = 𝔼 b, uniform k f b := by
  simp only [Extrapolate.score,GSWOneCircular.ideal,map_eq_bind_pure_comp,Function.comp_def,
    bind_assoc,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,expectation_pure]
  rw [NativePad.avg_prod,Finset.expect_comm]
  rfl

noncomputable def baseline (f : ViewObserver k) :=
  𝔼 s, |observe k f s (blank k) - 𝔼 b, uniform k f b|

theorem room : ∀ᶠ i in atTop, reserve i ≤ dimension i := by
  filter_upwards [NativeHints.room 1] with i hi
  rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
  omega

theorem base_bound (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (f : ViewObserver i),
        Mixture (StoredParity.Circuit.wires i) f (P.eval i) → baseline i f ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := NativeHints.stored_bound hl P
  refine ⟨ε,hε,?_⟩
  filter_upwards [h,room] with i hi hr
  intro f hf
  have ht := NativeHints.labels_fit i Finset.univ (by simpa using hr)
  have hb := hi _ ht (NativeHints.record i Finset.univ)
    (fun _ ↦ stamp (native i) (publicSamples i) (blank i)) (fun _ ↦ f) (fun _ ↦ hf)
  simpa only [baseline,NativeHints.as_message,ideal_mean] using hb

def Approx (f : ViewObserver k) (δ : ℝ) :=
  ∃ C : Phase, Covered k f C ∧ ∀ s, |observe k f s s - observeBody k f s (C s)| ≤ δ

theorem comparison (f : ViewObserver k) (C : Phase) {δ : ℝ}
    (hc : ∀ s, |observe k f s s - observeBody k f s (C s)| ≤ δ) :
    NativeHints.actualGap k f ≤ δ + total k f C + baseline k f := by
  unfold total baseline NativeHints.actualGap
  conv_rhs => lhs; lhs; rw [← Finset.expect_const
    (s := Finset.univ (α := Ks)) Finset.univ_nonempty δ]
  rw [← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  split
  · rw [deviation]
    have h := abs_sub_le (observe k f s s) (observeBody k f s (C s))
      (𝔼 b, uniform k f b)
    rw [abs_sub_comm (observe k f s (blank k))]
    exact (abs_sub_le _ _ _).trans (add_le_add (h.trans (add_le_add (hc s) le_rfl)) le_rfl)
  rename_i hs
  have he : s = blank k := by
    funext p
    exact Bool.eq_false_iff.mpr (fun h ↦ hs ⟨p,h⟩)
  have hd := (abs_nonneg _).trans (hc s)
  rw [he,sub_self,abs_zero]
  exact add_nonneg (add_nonneg hd le_rfl) (abs_nonneg _)

theorem bound (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (f : ViewObserver i),
        Mixture (StoredParity.Circuit.wires i) f (P.eval i) →
        ∀ δ, Approx i f δ → NativeHints.actualGap i f ≤ δ + ε i := by
  obtain ⟨ε,hε,he⟩ := mean_bound hl P
  obtain ⟨η,hη,ht⟩ := base_bound hl P
  refine ⟨_,negligible_ofReal_add hε hη,?_⟩
  filter_upwards [he,ht] with i hi hu
  intro f hf δ hd
  obtain ⟨C,hC,hc⟩ := hd
  rw [← add_assoc]
  exact (comparison i f C hc).trans
    (add_le_add (add_le_add le_rfl (hi f hf C hC)) (hu f hf))

theorem secure (hl : Hard dimension) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P) {δ : ℕ → ℝ} (hδ : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (ha : ∀ᶠ i in atTop, Approx i (f i) (δ i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  obtain ⟨ε,hε,h⟩ := bound hl P
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hδ hε)
  filter_upwards [h,ha] with i hi ht
  exact ENNReal.ofReal_le_ofReal ((NativeHints.actual_le _ _).trans (hi _ (hf i) _ ht))

theorem original (hl : Hard dimension) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P) (ha : ∀ᶠ i in atTop,
      Covered i (f i) (StoredParity.signal (native i) (publicSamples i))) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  apply secure hl P f hf (δ := fun _ ↦ 0)
  · simp only [ENNReal.ofReal_zero]
    exact negligible_zero
  filter_upwards [ha] with i hi
  exact ⟨_,hi,fun s ↦ by rw [NativeHints.genuine_body,sub_self,abs_zero]⟩

end

/-! ## Arbitrary summaries of the response vector alongside exposed words -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Body" => Correction.Affine.Body k

variable (T : Finset (Fin (dimension k)))

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank gadgetBlock)
open NativeHints (reserve translated expose)

def Summarized (f : ViewObserver k) (r : ℕ) :=
  ∀ b : Body, ∃ (L : Type) (_ : Fintype L), Fintype.card L ≤ 2^r ∧
    ∃ a : Ks → L, ∀ s t, NativeHints.record k T s = NativeHints.record k T t →
      a s = a t → centered k f (b + upperPart k T s) = centered k f (b + upperPart k T t)

theorem sufficient (f : ViewObserver k) {r : ℕ}
    (ht : reserve k + r ≤ T.card) (hs : Summarized k T f r) :
    Approx k f (NativeHints.penalty k) := by
  refine ⟨fun s ↦ body k T s + upperPart k T s,?_,NativeHints.erase_lower k f T⟩
  refine ⟨fun s ↦ Equiv.addRight (upperPart k T s),?_⟩
  intro b
  obtain ⟨L,_,hL,a,ha⟩ := hs b
  have hc := NativeHints.extra_fit k T (l := 0) ht L hL
  rw [pow_zero,one_mul] at hc
  let tag : Ks → NativeHints.Label k T × L := fun s ↦ (NativeHints.record k T s,a s)
  refine ⟨_,inferInstance,hc,tag,
    fun l ↦ (gadgetBlock k * NativeHints.linear k T l.1).transpose,fun _ ↦ 0,
    fun l ↦ b + upperPart k T (Function.invFun tag l),?_⟩
  intro s
  constructor
  · simp only [Equiv.coe_addRight,tag,body,NativeHints.proxy,mulVec_mulVec,vecMul_transpose]
    abel
  have he : tag s = tag (Function.invFun tag (tag s)) := Function.apply_invFun_apply.symm
  exact ha _ _ (congrArg Prod.fst he) (congrArg Prod.snd he)

theorem reads {X : Type} [Fintype X] (K : Body → X) (f : ViewObserver k) {r : ℕ}
    (hc : Fintype.card X ≤ 2^r) (hf : NativeHints.Reads k T K f) :
    Summarized k T f r := by
  intro b
  refine ⟨X,inferInstance,hc,fun s ↦ K (b + upperPart k T s),?_⟩
  intro s t _ h
  have he : expose k T (b + upperPart k T s) = expose k T (b + upperPart k T t) := by
    rw [NativeHints.expose_add,NativeHints.expose_add,NativeHints.cancel_upper,
      NativeHints.cancel_upper]
  funext A
  simp only [centered,uniform,hf _ _ _ he h]

theorem family (hl : Hard dimension) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P) (ha : ∀ᶠ i in atTop, ∃ (U : Finset (Fin (dimension i))) (r : ℕ),
      reserve i + r ≤ U.card ∧ Summarized i U (f i) r) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  apply secure hl P f hf NativeHints.penalty_small
  filter_upwards [ha] with i hi
  obtain ⟨U,r,hr,hs⟩ := hi
  exact sufficient i U _ hr hs

def capacity (i : ℕ) := dimension i - reserve i

theorem arbitrary (hl : Hard dimension) (P : Polynomial ℕ) (f : ∀ i, ViewObserver i)
    (hf : Small f P) (ha : ∀ᶠ i in atTop,
      ∃ K : Correction.Affine.Body i → Bits (capacity i),
        NativeHints.Reads i Finset.univ K (f i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) := by
  apply family hl P f hf
  filter_upwards [ha,room] with i hi hr
  obtain ⟨K,hK⟩ := hi
  refine ⟨Finset.univ,capacity i,?_,reads i _ K _ ?_ hK⟩
  · rw [Finset.card_univ,Fintype.card_fin,capacity,Nat.add_sub_of_le hr]
  · simp [Bits]

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeSketch
