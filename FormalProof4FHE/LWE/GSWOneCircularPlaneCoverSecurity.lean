import FormalProof4FHE.LWE.GSWOneCircularPlanePatchBound

/-! # Statistical estimates under a weighted cover of secret blocks -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PlaneCover
open OracleComp Matrix Filter Finset
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Extrapolate (score)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalDepth (law real_law zero_law)
open DigitSlice (Observers)
open BitPlane (charge)
open IntervalCover (noise)
open NativeInterior (outside outside_fixed)
open NativeBlock (Price)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open FreeSet (aux)
open GSWQuadraticPreimageGSW
open WindowGap (digits price Within Slow)
open WindowBlock (Sound)
open IntervalCover (radiusAt)
open PlanePatch (Accepts Tests)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

/-! ## Selecting a block with a possible shortfall in its cover -/

section
variable {X : Type}

theorem select (A : Finset X) (w c : X → ℝ) (p : X → Prop) [DecidablePred p]
    (x : X) (hx : p x) (hw : ∀ i ∈ A, 0 ≤ w i) (hc : ∀ i, c i ∈ Set.Icc (0:ℝ) 1)
    {e : ℝ} (he : 0 ≤ e) (h : 1 ≤ e + ∑ i ∈ A with p i, w i) :
    ∃ i, p i ∧ c i ≤ e + ∑ j ∈ A, w j * c j := by
  let B := A.filter p
  obtain ⟨i,hi,hm⟩ := exists_min_image (insert x B) c (insert_nonempty _ _)
  have hp : p i := by
    rcases mem_insert.mp hi with hi | hi
    · rwa [hi]
    exact (mem_filter.mp hi).2
  refine ⟨i,hp,?_⟩
  calc
    _ ≤ (e + ∑ j ∈ B, w j) * c i := le_mul_of_one_le_left (hc i).1 h
    _ = e * c i + ∑ j ∈ B, w j * c i := by rw [add_mul,sum_mul]
    _ ≤ e + ∑ j ∈ B, w j * c j := by
      refine add_le_add (mul_le_of_le_one_right he (hc i).2) (sum_le_sum fun j hj ↦ ?_)
      exact mul_le_mul_of_nonneg_left (hm j (mem_insert_of_mem hj)) (hw j (mem_filter.mp hj).1)
    _ ≤ _ := add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun j hj _ ↦ mul_nonneg (hw j hj) (hc j).1))

end

section
variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Move" => Bits (dimension k) → HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Choice" => Bits (dimension k) → Finset (Fin (dimension k))
local notation "Mid" => IntervalCover.noise k

def Cover (l h d : ℕ) (ε : ℝ) (D : offer) :=
  ∃ (A : Finset (Choice)) (w : (Choice) → ℝ) (e : Ks → ℝ),
    (∀ T ∈ A, Sound k T ∧ 0 ≤ w T) ∧ (∑ T ∈ A, w T) ≤ (l:ℝ) ∧
    (∀ s, 0 ≤ e s) ∧ (𝔼 s, e s) ≤ ε ∧
    ∀ s, 1 ≤ e s + ∑ T ∈ A with Accepts k h d D s (T s), w T

noncomputable def cost (D : offer) (s : Ks) (T : Choice) :=
  |law k Mid (outside k T) s D - law k Mid 0 s D|

theorem unit (D : offer) (s : Ks) (T : Choice) : cost k D s T ∈ Set.Icc (0:ℝ) 1 := by
  have hh (Y₁ : Move) : law k Mid Y₁ s D ∈ Set.Icc (0:ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg,by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one⟩
  exact ⟨abs_nonneg _,abs_sub_le_iff.mpr ⟨by linarith [(hh (outside k T)).2,(hh 0).1],
    by linarith [(hh (outside k T)).1,(hh 0).2]⟩⟩

variable {h d l : ℕ} {ε δ : ℝ}

set_option maxHeartbeats 1200000 in
theorem choice {D : ViewObserver k} {m : ℕ} (hm : Mixture wire D m)
    (hc : Cover k l h d ε D) (hδ : 0 ≤ δ)
    (he : ∀ T, Sound k T → (𝔼 s, cost k D s T) ≤ δ) :
    ∃ U : Choice, (∀ s, Accepts k h d D s (U s)) ∧
      (𝔼 s, cost k D s U) ≤ ε + (l:ℝ) * δ := by
  obtain ⟨A,w,e,hw,hl,hp,ha,hc⟩ := hc
  choose V hv ht using fun s ↦ select A w (cost k D s)
    (fun T ↦ Accepts k h d D s (T s)) (fun _ ↦ ∅)
    (PlanePatch.empty_block k hm h d s) (fun T hT ↦ (hw T hT).2) (unit k D s) (hp s) (hc s)
  let U : Choice := fun s ↦ V s s
  refine ⟨U,hv,?_⟩
  have hy : (𝔼 s, cost k D s U) ≤ 𝔼 s, (e s + ∑ T ∈ A, w T * cost k D s T) :=
    expect_le_expect fun s _ ↦ ht s
  refine hy.trans ?_
  rw [expect_add_distrib,expect_sum_comm]
  refine add_le_add ha (le_trans ?_ (mul_le_mul_of_nonneg_right hl hδ))
  rw [sum_mul]
  refine sum_le_sum fun T hT ↦ ?_
  rw [← mul_expect]
  exact mul_le_mul_of_nonneg_left (he T (hw T hT).1) (hw T hT).2

end

/-! ## A weighted cover with negligible average deficit -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "mark" => stamp (native k) (publicSamples k)
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Choice" => Bits (dimension k) → Finset (Fin (dimension k))
local notation "Mid" => IntervalCover.noise k
local notation "pay" P:arg => Polynomial.eval k (queryPoly P)
local notation "Start" => WindowGap.first k
local notation "t₀" d:arg => WindowGap.blocks k d

variable {h d l : ℕ} {ε δ : ℝ}

theorem menu {D : offer} (A : Finset (Choice))
    (ha : A.card ≤ l) (hs : ∀ T ∈ A, Sound k T)
    (hh : ∀ s, ∃ T ∈ A, Accepts k h d D s (T s)) : Cover k l h d 0 D := by
  refine ⟨A,fun _ ↦ 1,fun _ ↦ 0,fun T ht ↦ ⟨hs T ht,zero_le_one⟩,?_,fun _ ↦ le_rfl,by simp,?_⟩
  · simpa using (Nat.cast_le (α := ℝ)).mpr ha
  intro s
  obtain ⟨T,ht,h⟩ := hh s
  rw [zero_add]
  exact single_le_sum (f := fun _ ↦ (1:ℝ)) (fun _ _ ↦ zero_le_one) (mem_filter.mpr ⟨ht,h⟩)

theorem one {D : offer} (T : Choice) (hs : Sound k T)
    (hh : ∀ s, Accepts k h d D s (T s)) : Cover k 1 h d 0 D := by
  apply menu k {T} (by simp)
  · simpa
  exact fun s ↦ ⟨T,mem_singleton_self _,hh s⟩

theorem by_tests {D : offer} {m : ℕ} (hm : Mixture wire D m)
    (T : Choice) (hs : Sound k T) (hh : ∀ s, Tests k h D s (T s)) (d : ℕ) :
    Cover k 1 h d 0 D :=
  one k T hs (fun s ↦ PlanePatch.by_tests k hm s (T s) (hh s) d)

set_option maxHeartbeats 1200000 in
theorem conditional (P : Polynomial ℕ) (hp : Price k Mid (aux k) (pay P) 1 δ) (hδ : 0 ≤ δ)
    (hk : 1 ≤ k) (hl : digits k ≤ Start) (hd : Within k d)
    (D : offer) (hf : Mixture wire D (P.eval k)) (ha : Cover k l h d ε D) :
    (𝔼 s, |law k Mid mark s D - law k Mid 0 s D|) ≤
      charge k h + price k Start (t₀ d) (radiusAt k) + (ε + (l:ℝ)*(δ+δ)) := by
  have avg (T : Choice) (ht : Sound k T) : (𝔼 s, cost k D s T) ≤ δ+δ := by
    have hu := WindowBlock.translated k P hp hδ D hf T ht (outside k T) (outside_fixed k T ht.1)
    have hz := WindowBlock.translated k P hp hδ D hf T ht 0 (fun _ _ _ ↦ rfl)
    refine le_trans ?_ (add_le_add hu hz)
    rw [← expect_add_distrib]
    exact expect_le_expect fun s _ ↦ (abs_sub_le _ (score fair D) _).trans
      (add_le_add le_rfl (abs_sub_comm _ _).le)
  obtain ⟨U,hu,he⟩ := choice k hf ha (add_nonneg hδ hδ) avg
  refine le_trans ?_ (add_le_add (PlanePatch.selected k hk hl hd D U hu) he)
  rw [← expect_add_distrib]
  exact expect_le_expect fun s _ ↦ abs_sub_le _ _ _

theorem bound (P : Polynomial ℕ) (hp : Price k Mid (aux k) (pay P) 1 δ) (hδ : 0 ≤ δ)
    (hk : 1 ≤ k) (hl : digits k ≤ Start) (hd : Within k d)
    (D : offer) (hf : Mixture wire D (P.eval k)) (ha : Cover k l h d ε D) :
    advantage g N pub Mid D ≤
      charge k h + price k Start (t₀ d) (radiusAt k) + (ε + (l:ℝ)*(δ+δ)) := by
  change |score (GSWOneCircular.real g N pub Mid) D - score (GSWOneCircular.zero g N pub Mid) D| ≤ _
  rw [real_law,zero_law,← expect_sub_distrib]
  exact (abs_expect_le _ _).trans (conditional k P hp hδ hk hl hd D hf ha)

end

def Allowed (D : Observers) :=
  ∃ (P J : Polynomial ℕ) (h d : ℕ → ℕ) (ε : ℕ → ℝ), Slow d ∧
    negligible (fun k ↦ ENNReal.ofReal ((1/2:ℝ)^(h k))) ∧
    negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
    ∀ᶠ k in atTop, Mixture (wires k) (D k) (P.eval k) ∧
      Cover k (J.eval k) (h k) (d k) (ε k) (D k)

theorem secure (hp : IntervalDepth.Priced aux) (D : Observers) (h : Allowed D) :
    DigitSlice.Secure noise D := by
  obtain ⟨P,J,h,d,ε,hd,hh,he,hD⟩ := h
  obtain ⟨δ,ht,hc⟩ := hp (queryPoly P) 1
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add (negligible_ofReal_add (BitPlane.decay h hh)
      (WindowGap.interval (WindowGap.enough hd)))
      (negligible_ofReal_add he (scaled J (negligible_ofReal_add ht ht))))
  filter_upwards [eventually_ge_atTop 1,WindowGap.above,WindowGap.eventual hd,hD,hc]
    with i hi hl h₁ hu hv
  rw [Polynomial.eval_one] at hv
  exact ENNReal.ofReal_le_ofReal (bound i P hv.2 hv.1 hi hl h₁ _ hu.1 hu.2)

theorem family (hl : OuterLWE.Secure FreeSet.index aux) :
    Operational.Reusable noise ∧ ∀ D : Observers, Allowed D → DigitSlice.Secure noise D :=
  ⟨Operational.interval_correct,secure (OuterBlock.regular hl)⟩

end FormalProof4FHE.LWE.GSWOneCircular.PlaneCover
