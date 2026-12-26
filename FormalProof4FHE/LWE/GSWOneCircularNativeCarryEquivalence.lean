import FormalProof4FHE.LWE.GSWOneCircularNativeCarryTable

/-! # The fresh comparison reduces to a signed correction per pair -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeCarry
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)

open NativeXor (Layout Label pad record anchor parity code Fits val same)
open NativeHints (reference address relevant expose upperPart body observeBody penalty)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (observe blank levelRow Index)
open GSWQuadraticPreimageGSW

/-! ## Comparing an affine signal chosen by a label to zero -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Correction.Affine.Body k
variable {d : ℕ} (ι : Layout (dimension k) 1 d)

variable (T : Finset (Fin (dimension k)))

open NativeShort (price)
open NativeHints (translated translate_body as_message)
open NativeDense (encode label_eq)

noncomputable def distance (f : ViewObserver k) (Z : Ks → Body) :=
  𝔼 s, |observeBody k f s (Z s) - observe k f s (blank k)|

theorem alternatives (hl : Hard cubic) (P J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (L I : Type) [Fintype L] [Nonempty L] [Fintype I] [Nonempty I]
        (X : L × I ≃ Bits (dimension i)),
        (𝔼 l, price (fun a ↦ X (l,a)) (cubic (atRoot i))) ≤ J.eval i →
      ∀ (f : ViewObserver i), Mixture (StoredParity.Circuit.wires i) f (P.eval i) →
      ∀ (A : L → PlantedMasks.Mask i) (v : L → Correction.Affine.Body i)
        (Z : Bits (dimension i) → Correction.Affine.Body i),
        (∀ l a, Z (X (l,a)) = binaryEmbed (X (l,a)) ᵥ* A l + v l) →
        distance i f Z ≤ ε i := by
  obtain ⟨ε,hε,ht⟩ := NativeLift.stored_at cubic fits hl P J
  refine ⟨_,negligible_ofReal_add hε hε,?_⟩
  filter_upwards [ht] with i hi
  intro L I _ _ _ _ X hx f hf A v Z hz
  let F := fun s ↦ |observeBody i f s (Z s) - observe i f s (blank i)|
  let t := stamp (native i) (publicSamples i) (blank i)
  have h := hi L I (fun l a ↦ X (l,a)) hx
  have ha := h (fun l ↦ (- A l,v l)) (fun _ ↦ f) (fun _ ↦ hf)
  have hb := h (fun _ ↦ t) (fun _ ↦ f) (fun _ ↦ hf)
  change (𝔼 s, F s) ≤ _
  rw [← Fintype.expect_equiv X (fun p ↦ F (X p)) F (fun _ ↦ rfl),NativePad.avg_prod]
  refine le_trans ?_ (add_le_add ha hb)
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun l _ ↦ ?_
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun a _ ↦ ?_
  unfold F
  rw [hz,translate_body,as_message]
  exact (abs_sub_le _ _ _).trans (add_le_add le_rfl (abs_sub_comm _ _).le)

abbrev Place (i : ℕ) := Layout (dimension i) 1 (NativeTop.free i)

theorem negligible_distance (hl : Hard cubic) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (e : Place i) (U : Finset (Fin (dimension i))), (∀ p, e p ∈ U) →
        ∀ (f : ViewObserver i), Mixture (StoredParity.Circuit.wires i) f (P.eval i) →
          distance i f (model i e U) ≤ ε i := by
  obtain ⟨c,hc⟩ := exists_nat_ge (Real.exp 2 * (2 + Real.exp 17))
  obtain ⟨ε,hε,ht⟩ := alternatives hl P (Polynomial.C c)
  refine ⟨ε,hε,?_⟩
  filter_upwards [ht,eventually_ge_atTop (22464*22464)] with i hi hk
  intro e U hU f hf
  obtain ⟨A,v,h⟩ := model_affine i e U (by omega) hU
  refine hi _ _ (encode e) ?_ f hf A v _ ?_
  · simp only [NativeDense.mean,Finset.expect_const Finset.univ_nonempty,Polynomial.eval_C]
    exact (NativeTop.mean_bound i (Nat.le_sqrt.mpr hk)).trans hc
  intro l a
  rw [h,label_eq]

end

/-! ## The remaining comparison changes a signed carry only -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "pub" => publicSamples k
variable {d : ℕ} (ι : Layout (dimension k) 1 d)

variable (T : Finset (Fin (dimension k)))

open NativeShort (price)
open NativeHints (translated translate_body as_message)
open NativeDense (encode label_eq)
local notation "adv" f:arg => advantage (native k) N pub (fresh k) f

theorem model_shift (s : Ks) :
    model k ι T s + shift k T (turn ι s) = body k T s + upperPart k T s := by
  rw [model,corrected,add_assoc,sub_add_cancel]

noncomputable def gap (f : ViewObserver k) :=
  |𝔼 s, (observeBody k f s (model k ι T s + shift k T (turn ι s)) -
    observeBody k f s (model k ι T s))|

theorem bound (f : ViewObserver k) :
    |adv f - gap k ι T f| ≤ penalty k + distance k f (model k ι T) := by
  rw [NativeHints.advantage_eq,gap,distance]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  conv_rhs => lhs; rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty (penalty k)]
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [model_shift,show ∀ a b c d : ℝ, a - b - (c - d) = a - c + (d - b) from fun _ _ _ _ ↦ by ring]
  exact (abs_add_le _ _).trans (add_le_add (NativeHints.erase_lower k f T s) le_rfl)

theorem places (i : ℕ) : Nonempty (Place i) := by
  have hn : 0 < dimension i := by
    rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
    positivity
  have hs := Nat.sub_add_cancel (show 1 ≤ Nat.sqrt (dimension i) from Nat.sqrt_pos.mpr hn)
  have he : (NativeTop.free i + 1)^2 ≤ dimension i := by
    rw [NativeTop.free,hs,sq]
    exact Nat.sqrt_le _
  apply Function.Embedding.nonempty_of_card_le
  simpa [sq] using he

noncomputable def place (i : ℕ) : Place i := Classical.choice (places i)

theorem iff_gap (hl : Hard cubic) (P : Polynomial ℕ)
    (f : ∀ i, ViewObserver i) (hf : Small f P)
    (e : ∀ i, Place i) (U : ∀ i, Finset (Fin (dimension i)))
    (hU : ∀ᶠ i in atTop, ∀ p, e i p ∈ U i) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (f i))) ↔
    negligible (fun i ↦ ENNReal.ofReal (gap i (e i) (U i) (f i))) := by
  obtain ⟨ε,hε,ht⟩ := negligible_distance hl P
  have he := negligible_ofReal_add NativeHints.penalty_small hε
  constructor
  · intro h
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add h he)
    filter_upwards [ht,hU] with i hi hu
    apply ENNReal.ofReal_le_ofReal
    linarith [(abs_le.mp (bound i (e i) (U i) (f i))).1,hi _ _ hu _ (hf i)]
  intro h
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add h he)
  filter_upwards [ht,hU] with i hi hu
  apply ENNReal.ofReal_le_ofReal
  linarith [(abs_le.mp (bound i (e i) (U i) (f i))).2,hi _ _ hu _ (hf i)]

theorem circular_iff (hl : Hard cubic) :
    Circular ↔ ∀ (P : Polynomial ℕ) (f : ∀ i, ViewObserver i), Small f P →
      negligible (fun i ↦ ENNReal.ofReal (gap i (place i) Finset.univ (f i))) := by
  have h P f hf := iff_gap hl P f hf place (fun _ ↦ Finset.univ) (by simp)
  exact ⟨fun a P f hf ↦ (h P f hf).mp (a P f hf),fun a P f hf ↦ (h P f hf).mpr (a P f hf)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeCarry
