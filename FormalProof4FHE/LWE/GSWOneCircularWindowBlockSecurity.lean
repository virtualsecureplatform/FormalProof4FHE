import FormalProof4FHE.LWE.GSWOneCircularWindowStoredSecurity
import FormalProof4FHE.LWE.GSWOneCircularOuterBlockSecurity

/-! # A weighted cover by blocks of high internal products -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.WindowBlock
open Finset

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Extrapolate (score)
open NativeParity (offset)
open WindowBatch (Near)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open IntervalCover (radiusAt)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalDepth (law real_law zero_law)
open DigitSlice (Observers)
open WindowGap (digits price Within Slow)

open IntervalCover (noise)
open NativeInterior (outside outside_fixed)
open NativeBlock (Consistent Apart Price)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open FreeSet (aux)
open IntervalBits (low high band)
open WindowStored (Restricted)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open GSWQuadraticPreimageGSW

/-! ## Only high internal products need a restriction on mask entries -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "mark" => stamp (native k) (publicSamples k)
local notation "offer" => ViewObserver k
local notation "Positions" => Set (Fin (count k))
local notation "t₀" d:arg => WindowGap.blocks k d
local notation "Rows" => Finset (Fin (dimension k))
local notation "Choice" => Bits (dimension k) → Finset (Fin (dimension k))
local notation "Start" => WindowGap.first k
local notation "Mid" => IntervalCover.noise k
local notation "publicAt" => publicColumn (native k) (n := N) (p := pub)

def targets (T : Rows) (s : Ks) : Positions :=
  {c | high k T (band k) s c ≠ 0}

theorem public_free (T : Rows) (s : Ks) (i : Fin pub) :
    publicAt i ∉ targets k T s := by
  simp [targets,high,NativeHints.address_public]

theorem body_free (T : Rows) (s : Ks) (i : Fin N) (h : Fin (native k).levels) :
    levelRow k (i,0) h ∉ targets k T s := by
  change ¬ (high k T (band k) s (levelRow k (i,0) h) ≠ 0)
  apply not_not.mpr
  erw [high,NativeHints.address_body]

theorem internal (T : Rows) (s : Ks) (i j : Fin N) (h : Fin (native k).levels)
    (he : levelRow k (i,j.succ) h ∈ targets k T s) :
    IntervalBits.Live k T s i j ∧ Start ≤ h.val := by
  by_contra hn
  change high k T (band k) s (levelRow k (i,j.succ) h) ≠ 0 at he
  apply he
  erw [high,NativeHints.address_pair]
  exact ite_eq_right hn

theorem residual (T : Choice) (s : Ks) :
    Near (targets k (T s) s) Start (offset s (mark s - outside k T s)) := by
  have hs (A B : Obs) : offset s (A-B) = offset s A - offset s B := by
    rw [eq_sub_iff_add_eq,← NativeMeasure.offset_add,sub_add_cancel]
  have hr : offset s (mark s) =
      offset s (outside k T s) + high k (T s) (band k) s + low k (T s) (band k) s :=
    IntervalBits.phases k (T s) (band k) s
  rw [hs,hr,add_assoc,add_sub_cancel_left]
  intro c hc
  have hz : high k (T s) (band k) s c = 0 := not_not.mp hc
  rw [Pi.add_apply,hz,zero_add]
  exact IntervalBits.low_bound k _ _ _ c

theorem selected {d : ℕ} (hk : 1 ≤ k) (hl : digits k ≤ Start) (hd : Within k d)
    (D : offer) (T : Choice)
    (h : ∀ s, Restricted k s (targets k (T s) s) Start d D) :
    (𝔼 s, |law k Mid mark s D - law k Mid (outside k T) s D|) ≤
      price k Start (t₀ d) (radiusAt k) :=
  WindowStored.selected k (radiusAt k) hk hl (Nat.sub_le _ _) hd
    _ mark (outside k T) (fun _ ↦ D) h (residual k T)

end

/-! ## Weighted choice of the block used for each secret -/

section
variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Move" => Bits (dimension k) → HelperEntropy.Observation k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Choice" => Bits (dimension k) → Finset (Fin (dimension k))
local notation "Start" => WindowGap.first k
local notation "Mid" => IntervalCover.noise k
local notation "pay" P:arg => Polynomial.eval k (queryPoly P)

def Sound (T : Choice) := Consistent T ∧ ∀ s, aux k ≤ (T s).card

def Good (d : ℕ) (D : offer) (s : Ks) (T : Choice) :=
  Restricted k s (targets k (T s) s) Start d D

/-- A fractional cover, with mass at least one on admissible choices for each secret. -/
def Allows (l d : ℕ) (D : offer) :=
  ∃ (A : Finset (Choice)) (w : (Choice) → ℝ),
    (∀ T ∈ A, Sound k T ∧ 0 ≤ w T) ∧ (∑ T ∈ A, w T) ≤ (l:ℝ) ∧
    ∀ s, 1 ≤ ∑ T ∈ A with Good k d D s T, w T

theorem menu {l d : ℕ} {D : offer} (A : Finset (Choice))
    (ha : A.card ≤ l) (hs : ∀ T ∈ A, Sound k T)
    (hh : ∀ s, ∃ T ∈ A, Good k d D s T) : Allows k l d D := by
  refine ⟨A,fun _ ↦ 1,fun T ht ↦ ⟨hs T ht,zero_le_one⟩,?_,?_⟩
  · simpa using (Nat.cast_le (α := ℝ)).mpr ha
  intro s
  obtain ⟨T,ht,h⟩ := hh s
  exact single_le_sum (f := fun _ ↦ (1:ℝ)) (fun _ _ ↦ zero_le_one) (mem_filter.mpr ⟨ht,h⟩)

theorem one {d : ℕ} {D : offer} (T : Choice) (hs : Sound k T)
    (hh : ∀ s, Good k d D s T) : Allows k 1 d D := by
  apply menu k {T} (by simp)
  · simpa
  exact fun s ↦ ⟨T,mem_singleton_self _,hh s⟩

theorem minimum {ι : Type} (A : Finset ι) (w c : ι → ℝ) (p : ι → Prop)
    [DecidablePred p] (hw : ∀ i ∈ A, 0 ≤ w i) (hc : ∀ i, 0 ≤ c i)
    (h : 1 ≤ ∑ i ∈ A with p i, w i) :
    ∃ i ∈ A, p i ∧ c i ≤ ∑ j ∈ A, w j * c j := by
  let B := A.filter p
  have hb : B.Nonempty := by
    by_contra he
    change 1 ≤ ∑ i ∈ B, w i at h
    simp [not_nonempty_iff_eq_empty.mp he] at h
    norm_num at h
  obtain ⟨i,hi,ht⟩ := exists_min_image B c hb
  refine ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2,?_⟩
  calc
    c i ≤ (∑ j ∈ B, w j) * c i := le_mul_of_one_le_left (hc i) h
    _ ≤ ∑ j ∈ B, w j * c j := by
      rw [sum_mul]
      exact sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (ht j hj) (hw j (mem_filter.mp hj).1)
    _ ≤ ∑ j ∈ A, w j * c j :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j hj _ ↦ mul_nonneg (hw j hj) (hc j))

variable (P : Polynomial ℕ) {δ : ℝ}

theorem translated (hp : Price k Mid (aux k) (pay P) 1 δ) (hδ : 0 ≤ δ)
    (D : offer) (hf : Mixture wire D (P.eval k)) (T : Choice) (ht : Sound k T)
    (Z : Move) (hz : ∀ s v, Apart (T s) s v → Z v = Z s) :
    (𝔼 s, |law k Mid Z s D - score fair D|) ≤ δ := by
  let F := NativeResize.query k D ∘ Z
  have hg (s : Ks) := NativeResize.query_gate k _ P hf (Z s)
  have hm (s : Ks) : NativeBlock.Few k F (T s) s 1 := by
    refine ⟨{NativeBlock.row k (F s)},by simp,fun v hv ↦ ?_⟩
    simp only [Finset.mem_singleton,F,Function.comp_apply,hz s v hv]
  have hu := NativeBlock.priced k Mid hp hδ F hg T ht.1 hm
  have h₀ (s : Ks) : NativeBlock.shortfall k (aux k) (T s) = 0 := by
    simp [NativeBlock.shortfall,not_lt.mpr (ht.2 s)]
  simp only [NativeBlock.loss,F,Function.comp_apply,NativeResize.query_fair,
    h₀,expect_const univ_nonempty,add_zero] at hu
  exact hu

end

/-! ## The stored challenge for polynomial circuits with an admissible block -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "mark" => stamp (native k) (publicSamples k)
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "t₀" d:arg => WindowGap.blocks k d
local notation "Choice" => Bits (dimension k) → Finset (Fin (dimension k))
local notation "Start" => WindowGap.first k
local notation "Mid" => IntervalCover.noise k
local notation "pay" P:arg => Polynomial.eval k (queryPoly P)

variable {l d : ℕ} {δ : ℝ}

theorem choose_block (D : offer) (ha : Allows k l d D)
    (C : Ks → (Choice) → ℝ) (hc : ∀ s T, 0 ≤ C s T) (hδ : 0 ≤ δ)
    (he : ∀ T, Sound k T → (𝔼 s, C s T) ≤ δ) :
    ∃ U : Choice, Sound k U ∧ ∃ V : Ks → (Choice),
      (∀ s, Good k d D s (V s)) ∧ (𝔼 s, C s (V s)) ≤ (l:ℝ) * δ := by
  obtain ⟨A,w,hw,hl,h⟩ := ha
  choose V hv hg h₀ using fun s ↦ minimum A w (C s) (Good k d D s)
    (fun T ht ↦ (hw T ht).2) (hc s) (h s)
  let z : Ks := fun _ ↦ false
  refine ⟨V z,(hw _ (hv z)).1,V,hg,(expect_le_expect fun s _ ↦ h₀ s).trans ?_⟩
  rw [expect_sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hl hδ)
  rw [sum_mul]
  apply sum_le_sum
  intro T ht
  rw [← mul_expect]
  exact mul_le_mul_of_nonneg_left (he T (hw T ht).1) (hw T ht).2

variable (P : Polynomial ℕ)

theorem conditional (hp : Price k Mid (aux k) (pay P) 1 δ) (hδ : 0 ≤ δ)
    (hk : 1 ≤ k) (hl : digits k ≤ Start) (hd : Within k d)
    (D : offer) (hf : Mixture wire D (P.eval k)) (ha : Allows k l d D) :
    (𝔼 s, |law k Mid mark s D - law k Mid 0 s D|) ≤
      price k Start (t₀ d) (radiusAt k) + (l:ℝ) * δ + δ := by
  obtain ⟨U,hu,V,hv,he⟩ := choose_block k D ha
    (fun s T ↦ |law k Mid (outside k T) s D - score fair D|)
    (fun _ _ ↦ abs_nonneg _) hδ (fun T ht ↦ translated k P hp hδ D hf T ht
      (outside k T) (outside_fixed k T ht.1))
  let T : Choice := fun s ↦ V s s
  have h₁ := selected k hk hl hd D T (d := d) hv
  have h₂ : (𝔼 s, |law k Mid (outside k T) s D - score fair D|) ≤ (l:ℝ) * δ := he
  have h₃ := translated k P hp hδ D hf U hu 0 (fun _ _ _ ↦ rfl)
  refine le_trans ?_ (add_le_add (add_le_add h₁ h₂) h₃)
  rw [← expect_add_distrib,← expect_add_distrib]
  apply expect_le_expect
  intro s _
  refine (abs_sub_le _ (score fair D) _).trans (add_le_add ?_ (abs_sub_comm _ _).le)
  exact abs_sub_le _ _ _

theorem cost (hp : Price k Mid (aux k) (pay P) 1 δ) (hδ : 0 ≤ δ)
    (hk : 1 ≤ k) (hl : digits k ≤ Start) (hd : Within k d)
    (D : offer) (hf : Mixture wire D (P.eval k)) (ha : Allows k l d D) :
    advantage g N pub Mid D ≤ price k Start (t₀ d) (radiusAt k) + (l:ℝ) * δ + δ := by
  change |score (GSWOneCircular.real g N pub Mid) D - score (GSWOneCircular.zero g N pub Mid) D| ≤ _
  rw [real_law,zero_law,← expect_sub_distrib]
  exact (abs_expect_le _ _).trans (conditional k P hp hδ hk hl hd D hf ha)

end

def Allowed (D : Observers) :=
  ∃ (P J : Polynomial ℕ) (d : ℕ → ℕ), Slow d ∧
    ∀ᶠ i in atTop, Mixture (wires i) (D i) (P.eval i) ∧ Allows i (J.eval i) (d i) (D i)

theorem secure (hp : IntervalDepth.Priced aux) (D : Observers) (h : Allowed D) :
    DigitSlice.Secure noise D := by
  obtain ⟨P,J,d,hd,hD⟩ := h
  obtain ⟨δ,he,hc⟩ := hp (queryPoly P) 1
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add (negligible_ofReal_add
      (WindowGap.interval (WindowGap.enough hd)) (scaled J he)) he)
  filter_upwards [eventually_ge_atTop 1,WindowGap.above,WindowGap.eventual hd,hD,hc]
    with i hi hl h₁ hh hu
  rw [Polynomial.eval_one] at hu
  exact ENNReal.ofReal_le_ofReal (cost i P hu.2 hu.1 hi hl h₁ _ hh.1 hh.2)

theorem family (hl : OuterLWE.Secure FreeSet.index aux) :
    Operational.Reusable noise ∧ ∀ D : Observers, Allowed D → DigitSlice.Secure noise D :=
  ⟨Operational.interval_correct,secure (OuterBlock.regular hl)⟩

end FormalProof4FHE.LWE.GSWOneCircular.WindowBlock
