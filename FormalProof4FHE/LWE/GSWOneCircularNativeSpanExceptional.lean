import FormalProof4FHE.LWE.GSWOneCircularNativeSpanTail

/-! # The remaining comparison on the original self-message -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeSpan
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open HelperEntropy

open NativeHints

open NativeAux

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "im" => HelperEntropy.Image k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k

local notation "cardS" => (Fintype.card (Bits (dimension k)) : ℝ)
local notation "cardI" => (Fintype.card (HelperEntropy.Image k) : ℝ)
local notation "Kernel" => Bits (dimension k) → Bits (dimension k) → ℝ

open Switch.Slice (coefficient)
local notation "Sets" => Bits (dimension k) → Finset (Bits (dimension k))

local notation "uniformView" => GSWOneCircular.ideal (native k) N pub

noncomputable def retained (d : offer) (s : Ks) :=
  if s ∈ exceptional k d s then change k d s s else 0

noncomputable def retainedGap (d : offer) := |𝔼 s, retained k d s|

theorem retained_error (d : offer) :
    |advantage g N pub (fresh k) d - retainedGap k d| ≤ tailMean k d := by
  rw [advantage_eq,retainedGap]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
  refine le_trans ?_ (Finset.le_sup' (tailValue k d s) (Finset.mem_univ s))
  by_cases h : s ∈ exceptional k d s <;> simp [tailValue,retained,h,change]

theorem iff_retained (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) ↔
    negligible (fun i ↦ ENNReal.ofReal (retainedGap i (d i))) := by
  have he := tail_security hl P d hd
  constructor
  · intro h
    refine negligible_of_le ?_ (negligible_ofReal_add h he)
    intro i
    apply ENNReal.ofReal_le_ofReal
    linarith only [(abs_le.mp (retained_error i (d i))).1]
  intro h
  refine negligible_of_le ?_ (negligible_ofReal_add h he)
  intro i
  apply ENNReal.ofReal_le_ofReal
  linarith only [(abs_le.mp (retained_error i (d i))).2]

theorem circular_iff_retained (hl : Hard dimension) :
    Circular ↔ ∀ (P : Polynomial ℕ) (d : ∀ i, ViewObserver i), Small d P →
      negligible (fun i ↦ ENNReal.ofReal (retainedGap i (d i))) :=
  ⟨fun h P d hd ↦ (iff_retained hl P d hd).mp (h P d hd),
    fun h P d hd ↦ (iff_retained hl P d hd).mpr (h P d hd)⟩

/-- A separate set of alternatives for each encryption secret.
Only the mean over the alternatives must compare with the diagonal. -/
def Alternatives (d : offer) (η : ℝ) :=
  ∃ Z : Sets, (∀ s, capacity k ≤ (Z s).card) ∧
    conditionalGap k d ≤ η + 𝔼 s, 𝔼 t ∈ Z s, |change k d s t|

theorem alternatives_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) (η : ℕ → ℝ)
    (hη : negligible (fun i ↦ ENNReal.ofReal (η i)))
    (h : ∀ᶠ i in atTop, Alternatives i (d i) (η i)) :
    negligible (fun i ↦ ENNReal.ofReal (conditionalGap i (d i))) := by
  obtain ⟨δ,hδ,he⟩ := weighted_security hl P
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hη hδ)
  filter_upwards [he,h] with i hi ht
  obtain ⟨Z,hZ,hu⟩ := ht
  have hm := hi _ (hd i) _ (menu_spread i Z (fun s ↦ Or.inr (hZ s)))
  simp only [weightedGap,onSet_sum] at hm
  exact ENNReal.ofReal_le_ofReal (hu.trans (add_le_add le_rfl hm))

theorem ties_suffice (d : offer)
    (h : ∀ s, capacity k ≤ (atLeast k d s s).card) : Alternatives k d 0 := by
  refine ⟨_,h,?_⟩
  rw [zero_add]
  apply Finset.expect_le_expect
  intro s _
  apply Finset.le_expect (Finset.card_pos.mp ((capacity_pos k).trans_le (h s)))
  exact fun t ht ↦ (Finset.mem_filter.mp ht).2

end FormalProof4FHE.LWE.GSWOneCircular.NativeSpan
