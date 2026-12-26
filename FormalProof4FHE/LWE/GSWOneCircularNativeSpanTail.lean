import FormalProof4FHE.LWE.GSWOneCircularNativeSpanWeighted

/-! # A short exceptional list of full GSW messages for each encryption secret -/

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

def capacity := 2^(bits k + k)

theorem capacity_pos : 0 < capacity k := by unfold capacity; positivity

theorem spread_of_pointwise (K : Kernel) (hn : ∀ s t, 0 ≤ K s t)
    (hs : ∀ s, ∑ t, K s t ≤ 1) (hc : ∀ s t, K s t ≤ 1 / (capacity k : ℝ)) :
    Spread k K := by
  refine ⟨hn,hs,?_⟩
  have hr (s : Ks) : ∑ t, (K s t)^2 ≤ 1 / (capacity k : ℝ) := by
    simp only [sq]
    refine le_trans (Finset.sum_le_sum (fun t _ ↦ mul_le_mul_of_nonneg_left
      (hc s t) (hn s t))) ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (by positivity) (hs s)
  refine (Finset.sum_le_sum (s := Finset.univ) fun s _ ↦ hr s).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one_div,
    div_le_iff₀ (Nat.cast_pos.mpr (capacity_pos k))]
  rw [← Nat.cast_mul]
  apply Nat.cast_le.mpr
  rw [NativeHints.budget,capacity,← pow_add]
  simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  apply Nat.pow_le_pow_right (by decide)
  unfold remaining NativeAux.bits
  omega

noncomputable def onSet {I : Type} (A : Finset I) (x : I) : ℝ :=
  if x ∈ A then 1 / (A.card : ℝ) else 0

theorem onSet_sum {I : Type} [Fintype I] (A : Finset I) (f : I → ℝ) :
    ∑ x, onSet A x * f x = 𝔼 x ∈ A, f x := by
  simp only [onSet,ite_mul,zero_mul,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,← Finset.mul_sum,Finset.expect_eq_sum_div_card]
  ring

theorem menu_spread (Z : Sets) (h : ∀ s, Z s = ∅ ∨ capacity k ≤ (Z s).card) :
    Spread k (fun s ↦ onSet (Z s)) := by
  apply spread_of_pointwise
  · intro s t
    unfold onSet
    split <;> positivity
  · intro s
    have he := onSet_sum (Z s) (fun _ ↦ 1)
    simp only [mul_one] at he
    rw [he]
    rcases (Z s).eq_empty_or_nonempty with hh|hh
    · simp [hh]
    rw [Finset.expect_const hh]
  intro s t
  rcases h s with hh|hh
  · simp [onSet,hh]
  unfold onSet
  split
  · exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (capacity_pos k)) (Nat.cast_le.mpr hh)
  positivity

noncomputable def atLeast (d : offer) (s t : Ks) :=
  Finset.univ.filter fun u ↦ |change k d s t| ≤ |change k d s u|

/-- Ties count in full. A flat maximum attained at the capacity is excluded. -/
noncomputable def exceptional (d : offer) (s : Ks) :=
  Finset.univ.filter fun t ↦ (atLeast k d s t).card < capacity k

theorem exceptional_card (d : offer) (s : Ks) : (exceptional k d s).card < capacity k := by
  rcases (exceptional k d s).eq_empty_or_nonempty with he|he
  · rw [he,Finset.card_empty]
    exact capacity_pos k
  obtain ⟨t,ht,hm⟩ := Finset.exists_min_image _ (fun t ↦ |change k d s t|) he
  exact lt_of_le_of_lt (Finset.card_le_card (fun u hu ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm u hu⟩)) (Finset.mem_filter.mp ht).2

noncomputable def tailValue (d : offer) (s t : Ks) :=
  if t ∈ exceptional k d s then 0 else |change k d s t|

noncomputable def tailMean (d : offer) :=
  𝔼 s, Finset.univ.sup' Finset.univ_nonempty (tailValue k d s)

theorem tail_witness (d : offer) :
    ∃ K, Spread k K ∧ tailMean k d ≤ weightedGap k d K := by
  have he (s : Ks) : ∃ A : Finset (Bits N), (A = ∅ ∨ capacity k ≤ A.card) ∧
      Finset.univ.sup' Finset.univ_nonempty (tailValue k d s) ≤ 𝔼 t ∈ A, |change k d s t| := by
    obtain ⟨t,_,ht⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (tailValue k d s)
    rw [ht,tailValue]
    split
    · exact ⟨∅,.inl rfl,by simp⟩
    next h =>
      have ha : capacity k ≤ (atLeast k d s t).card := by simpa [exceptional] using h
      refine ⟨_,.inr ha,Finset.le_expect (Finset.card_pos.mp ((capacity_pos k).trans_le ha)) ?_⟩
      exact fun u hu ↦ (Finset.mem_filter.mp hu).2
  choose Z hZ hu using he
  refine ⟨_,menu_spread k Z hZ,?_⟩
  simp only [weightedGap,onSet_sum]
  exact Finset.expect_le_expect fun _ _ ↦ hu _

theorem tail_security (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) : negligible (fun i ↦ ENNReal.ofReal (tailMean i (d i))) := by
  obtain ⟨δ,hδ,he⟩ := weighted_security hl P
  refine negligible_of_eventuallyLE ?_ hδ
  filter_upwards [he] with i hi
  obtain ⟨K,hK,h⟩ := tail_witness i (d i)
  exact ENNReal.ofReal_le_ofReal (h.trans (hi _ (hd i) K hK))

end FormalProof4FHE.LWE.GSWOneCircular.NativeSpan
