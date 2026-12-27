import FormalProof4FHE.LWE.GSWOneCircularResponseSpreadDensity

/-! # Approximate agreement of the acceptance gaps near a fixed response -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ResponseSpread
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open RowAverages (profile deviation part)
open ResponseRank (translates)
open Extrapolate (score)

open RowShiftRank (phase)
open PairBalance (test)
open CommonResponse (gap)

/-! ## Relating simultaneous shifts to the existing circuit game -/

section

open NativeShift (shifted shifted_gates)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "pub" => publicSamples k
local notation "testLaw" => NativeHints.translated k

local notation "Y" => Affine.Body k

local notation "adv" => advantage (native k) N pub (fresh k)

theorem shift_score (D : offer) (s : Ks) (u w : Y) :
    score (testLaw s (0,w)) (shifted k D (0,u)) =
    score (testLaw s (0,u+w)) D := by
  simp only [NativeHints.translated,Extrapolate.score,map_eq_bind_pure_comp,
    Function.comp_def,bind_assoc,LawfulMonad.pure_bind,NativeShift.shifted,
    unpack,readView_storeTranscript,
    add_assoc,Prod.mk_add_mk,add_zero,add_comm w u]

theorem shifted_advantage (D : offer) (u : Y) :
    adv (shifted k D (0,u)) = |gap k D u| := by
  rw [CommonResponse.origin]
  simp only [gap,CommonResponse.value,Bool.false_eq_true,ite_true,ite_false,zero_add,
    shift_score,add_zero]

theorem maximizing (D : offer) : ∃ u : Y, ∀ w, |gap k D w| ≤ |gap k D u| := by
  obtain ⟨u,_,hu⟩ := Finset.exists_max_image Finset.univ (fun w ↦ |gap k D w|)
    Finset.univ_nonempty
  exact ⟨u,fun w ↦ hu w (Finset.mem_univ _)⟩

end

section

theorem uniform (hc : Circular) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hd : Small D P) (u : ∀ i, Affine.Body i) :
    negligible (fun i ↦ ENNReal.ofReal |gap i (D i) (u i)|) := by
  simp_rw [← shifted_advantage]
  exact hc (queryPoly P) _ fun i ↦ shifted_gates i P _ (hd i) _

end

end

/-! ## Spreading a single point over a large set at negligible cost -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Half" => (1/2:ℝ)^k
local notation "offer" => ViewObserver k
local notation "pub" => publicSamples k

local notation "Y" => Affine.Body k

local notation "adv" => advantage (native k) N pub (fresh k)

def Near (D : offer) (u : Y) (δ : ℝ) : Prop :=
  ∃ T : Finset Y, Fintype.card Y ≤ 2^(N-2*k) * T.card ∧
    ∀ w ∈ T, |gap k D u| ≤ δ + |gap k D w|

theorem small_near (D : offer) (u : Y) (δ : ℝ) (h : |gap k D u| ≤ δ) :
    Near k D u δ := by
  refine ⟨Finset.univ,?_,fun w _ ↦ h.trans (le_add_of_nonneg_right (abs_nonneg _))⟩
  rw [Finset.card_univ]
  exact Nat.le_mul_of_pos_left _ (by positivity)

theorem at_origin (D : offer) (h : 2*k ≤ N) (δ : ℝ) (hs : Near k D 0 δ) :
    adv D ≤ δ + Half := by
  obtain ⟨T,hd,he⟩ := hs
  rw [CommonResponse.origin]
  exact large k D h T hd 0 δ he

end

section

local notation "Adv" => fun (i : ℕ) (D : ViewObserver i) ↦
  advantage (native i) (dimension i) (publicSamples i) (fresh i) D

def Spread (D : ∀ i, ViewObserver i) : Prop :=
  ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ i in atTop, ∀ u, Near i (D i) u (δ i)

theorem origin (D : ∀ i, ViewObserver i) (δ : ℕ → ℝ)
    (hδ : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (hs : ∀ᶠ i in atTop, Near i (D i) 0 (δ i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add hδ DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [hs,OppositePlant.room] with i hi hh
  unfold OppositePlant.Room at hh
  exact ENNReal.ofReal_le_ofReal (at_origin i _ (by omega) _ hi)

theorem original (D : ∀ i, ViewObserver i) (hs : Spread D) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨δ,hδ,he⟩ := hs
  exact origin D δ hδ (he.mono fun _ hi ↦ hi 0)

theorem of_circular (hc : Circular) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hd : Small D P) : Spread D := by
  choose u hu using fun i ↦ maximizing i (D i)
  refine ⟨fun i ↦ |gap i (D i) (u i)|,uniform hc P D hd u,Eventually.of_forall ?_⟩
  exact fun i w ↦ small_near i (D i) w _ (hu i w)

theorem circular_iff : Circular ↔
    ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P → Spread D :=
  ⟨of_circular,fun h P D hd ↦ original D (h P D hd)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.ResponseSpread
