import FormalProof4FHE.LWE.GSWOneCircularWalshShatterGrowth

/-! # Statistical security for the full stored key from sampled mask patterns -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PlaneSample
open OracleComp Matrix Filter Finset
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Extrapolate (score)
open NativeParity (offset offset_run)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (width)
open StoredParity.Circuit.Correction
open StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalDepth (law real_law zero_law)
open DigitSlice (Observers coefficient bill)
open BitPlane (Flat Varies charge)
open IntervalCover (noise)
open IntervalBits (out)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (Index product levelRow signal_product at_level at_public)
open GSWQuadraticPreimageGSW
open WalshShatter (Fits Count)
open WalshSample (Few)

/-! ## Randomized comparisons across one mask position -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Body" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Col" => Fin (count k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Masks" => Bits (dimension k) → PlantedMasks.Mask k
local notation "Call" => (StoredParity.Circuit.Correction.Affine.Body k → Bits (dimension k) → ℝ)

/-- The mixture and the comparison rules may depend on the frozen mask bits. -/
def Limited (h : ℕ) (F : Call) :=
  ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (G : I → Call),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    (∀ i y x, G i y x ∈ Set.Icc (0:ℝ) 1) ∧ (∀ i, Few (G i) h) ∧
    ∀ y x, F y x = ∑ i, w i * G i y x

def At (h : ℕ) (D : offer) (c : Col) (l : ℕ) :=
  2*h ≤ N ∧ ∀ A : Masks, Varies k c l A →
    Limited k h (fun y x ↦ out k D (A x,y))

theorem pure_rule {h b d : ℕ} {F : Call} (hp : ∀ y x, F y x ∈ Set.Icc (0:ℝ) 1)
    (hf : Count F b d) (hb : Fits N h b d) : Limited k h F := by
  refine ⟨Unit,inferInstance,fun _ ↦ 1,fun _ ↦ F,by simp,by simp,
    fun _ ↦ hp,fun _ ↦ WalshShatter.few hf hb,?_⟩
  simp

theorem simple {h b d : ℕ} (D : offer) (c : Col) (l : ℕ) (hb : Fits N h b d)
    (hf : ∀ A : Masks, Varies k c l A → Count (fun y x ↦ out k D (A x,y)) b d) :
    At k h D c l := by
  refine ⟨by unfold Fits at hb; omega,fun A ha ↦ pure_rule k ?_ (hf A ha) hb⟩
  exact fun y x ↦ ⟨ENNReal.toReal_nonneg,(le_abs_self _).trans (DigitSlice.unit k D _)⟩

theorem flat {h : ℕ} {D : offer} {c : Col} {l : ℕ} (hf : At k h D c l) :
    Flat k (out k D) c l ((2:ℝ)^(N-2*h)) := by
  intro A ha y
  obtain ⟨I,_,w,G,hw,hs,hg,hb,he⟩ := hf.2 A ha
  simp only at he
  simp_rw [he]
  exact NativeDiagonal.energy_mix hw hs (fun i ↦ G i ∘ y) fun i ↦
    WalshSample.limit (hg i) (hb i) y

theorem envelope (h : ℕ) (D : offer) (c : Col) (l : ℕ) :
    ∃ a : Ks → ℝ, (𝔼 s, a s) ≤ (1/2:ℝ)^h ∧ ∀ s, 0 ≤ a s ∧
      (l < W → At k h D c l → ∀ v, |coefficient k (out k D) s c l v| ≤ a s) := by
  by_cases he : l < W ∧ At k h D c l
  · obtain ⟨hl,hf⟩ := he
    obtain ⟨a,ha,hv⟩ := BitPlane.envelope k _ _ hl (Nat.sub_add_cancel hf.1).le (flat k hf)
    exact ⟨a,ha,fun s ↦ ⟨(hv s).1,fun _ _ ↦ (hv s).2⟩⟩
  exact ⟨fun _ ↦ 0,by simp only [expect_const univ_nonempty]; positivity,
    fun _ ↦ ⟨le_rfl,fun hl hf ↦ (he ⟨hl,hf⟩).elim⟩⟩

end

/-! ## Simultaneous comparison of all supported response shifts -/

section
variable (k : ℕ)
local notation "W" => width k
local notation "Ks" => Bits (dimension k)
local notation "Move" => Bits (dimension k) → HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Col" => Fin (count k)
local notation "Charges" => Fin (count k) → ℕ → Bits (dimension k) → ℝ
local notation "R" => ZMod (modulus k)

def Supported (h : ℕ) (D : offer) (c : Col) (x : R) :=
  ∃ (b : ℕ) (a : R), b ≤ W ∧ x = 2^b*a ∧ ∀ l ∈ Ico b W, At k h D c l

theorem zero_supported (h : ℕ) (D : offer) (c : Col) : Supported k h D c 0 :=
  ⟨W,0,le_rfl,by simp,by simp⟩

def Bounds (h : ℕ) (D : offer) (b : Charges) :=
  ∀ c l s, 0 ≤ b c l s ∧
    (l < W → At k h D c l → ∀ v, |coefficient k (out k D) s c l v| ≤ b c l s)

theorem budget (h : ℕ) (D : offer) :
    ∃ b, Bounds k h D b ∧ (𝔼 s, ∑ c, bill k b s c) ≤ charge k h := by
  choose b ha hb using envelope k h D
  refine ⟨b,hb,?_⟩
  rw [expect_sum_comm]
  have hc (c : Col) : (𝔼 s, bill k b s c) ≤ 2 * ((W:ℝ)*(1/2:ℝ)^h) := by
    unfold bill
    rw [← mul_expect,expect_sum_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    simpa only [sum_const,card_range,nsmul_eq_mul] using
      sum_le_sum (s := range W) fun l _ ↦ ha c l
  simpa only [BitPlane.charge,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) fun c _ ↦ hc c

variable {h : ℕ} {D : ViewObserver k}
  {b : Fin (count k) → ℕ → Bits (dimension k) → ℝ}

theorem column (hb : Bounds k h D b) (s : Ks) (v : Y) (c : Col) (x : R)
    (hx : Supported k h D c x) :
    |IntervalBits.mass k (out k D) s (v + Pi.single c x) - IntervalBits.mass k (out k D) s v| ≤
      bill k b s c := by
  obtain ⟨r,a,hr,rfl,ha⟩ := hx
  refine (DigitSlice.column k (out k D) s v c a hr (fun l ↦ b c l s)
    (fun l hl ↦ (hb c l s).2 (mem_Ico.mp hl).2 (ha l hl))).trans ?_
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (fun _ hu ↦ mem_range.mpr (mem_Ico.mp hu).2) (fun l _ _ ↦ (hb c l s).1)) (by norm_num)

theorem columns (hb : Bounds k h D b) (s : Ks) (x : Y)
    (hx : ∀ c, Supported k h D c (x c)) (v : Y) (A : Finset Col) :
    |IntervalBits.mass k (out k D) s (v + ∑ c ∈ A, Pi.single c (x c)) -
      IntervalBits.mass k (out k D) s v| ≤ ∑ c ∈ A, bill k b s c := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    rw [sum_insert ha,sum_insert ha,add_comm (Pi.single _ _),← add_assoc]
    exact (abs_sub_le _ _ _).trans (add_le_add (column k hb s _ _ _ (hx a)) ih)

theorem shift (hb : Bounds k h D b) (s : Ks) (x v : Y)
    (hx : ∀ c, Supported k h D c (x c)) :
    |IntervalBits.mass k (out k D) s (v+x) - IntervalBits.mass k (out k D) s v| ≤
      ∑ c, bill k b s c := by
  have he : (∑ c, Pi.single c (x c)) = x := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  simpa only [he] using columns k hb s x hx v univ

theorem fixed (χ : ProbComp R) (hb : Bounds k h D b) (s : Ks) (Y₁ Y₂ : Move)
    (hx : ∀ c, Supported k h D c ((offset s (Y₁ s) - offset s (Y₂ s)) c)) :
    |law k χ Y₁ s D - law k χ Y₂ s D| ≤ ∑ c, bill k b s c := by
  rw [law,law,offset_run,offset_run χ s (Y₂ s)]
  change |IntervalDepth.observe k χ D s (offset s (Y₁ s)) -
    IntervalDepth.observe k χ D s (offset s (Y₂ s))| ≤ _
  rw [IntervalDepth.response_eq,IntervalDepth.response_eq]
  apply DigitSlice.expect_bound
  intro e
  have ht := shift k hb s _ (offset s (Y₂ s) + e) hx
  rw [show offset s (Y₂ s) + e + (offset s (Y₁ s) - offset s (Y₂ s)) =
      offset s (Y₁ s) + e by abel] at ht
  simpa only [IntervalBits.mass,IntervalBits.frame,add_assoc] using! ht

theorem selected (χ : ProbComp R) (Y₁ Y₂ : Move) (D : offer) (h : ℕ)
    (hx : ∀ s c, Supported k h D c ((offset s (Y₁ s) - offset s (Y₂ s)) c)) :
    (𝔼 s, |law k χ Y₁ s D - law k χ Y₂ s D|) ≤ charge k h := by
  obtain ⟨b,hb,he⟩ := budget k h D
  exact (expect_le_expect fun s _ ↦ fixed k χ hb s _ _ (hx s)).trans he

end

/-! ## The full fresh key for observers with bounded patterns -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "Ks" => Bits (dimension k)
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "mark" => stamp (native k) (publicSamples k)
local notation "offer" => ViewObserver k
local notation "Obs" => HelperEntropy.Observation k
local notation "Col" => Fin (count k)
local notation "R" => ZMod (modulus k)
local notation "Level" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))

def Controls (h : ℕ) (D : offer) :=
  ∀ (i : Index k) (r : Level) (l : ℕ), r.val ≤ l → l < W → At k h D (levelRow k i r) l

theorem supports {h : ℕ} {D : ViewObserver k} (hd : Controls k h D) (s : Ks) (c : Col) :
    Supported k h D c ((offset s (mark s)) c) := by
  rw [NativePatch.stamp_offset,← signal_product]
  refine NativePad.columns k (P := fun j ↦ Supported k h D j
    ((Worst.PublicRelation.Lifted.gadgetBlock k *ᵥ product k s) j)) ?_ ?_ c
  · intro j
    rw [at_public]
    exact zero_supported k _ _ _
  intro i j r
  rw [at_level]
  have ha : ∀ l ∈ Ico r.val W, At k h D (levelRow k (i,j) r) l :=
    fun l hl ↦ hd _ _ _ (mem_Ico.mp hl).1 (mem_Ico.mp hl).2
  split
  · exact ⟨r.val,_,r.isLt.le,rfl,ha⟩
  exact ⟨r.val,-(product k s (i,j)),r.isLt.le,by rw [neg_mul,mul_neg],ha⟩

theorem statistical (χ : ProbComp R) {h : ℕ} {D : ViewObserver k} (hd : Controls k h D) :
    (𝔼 s, |law k χ mark s D - law k χ 0 s D|) ≤ charge k h := by
  refine selected k χ mark 0 D h fun s c ↦ ?_
  have hz : offset s (0 : Obs) = 0 := by simp [NativeParity.offset]
  rw [Pi.zero_apply,hz,sub_zero]
  exact supports k hd s c

theorem finite (χ : ProbComp R) {h : ℕ} {D : ViewObserver k} (hd : Controls k h D) :
    advantage g N pub χ D ≤ charge k h := by
  change |score (GSWOneCircular.real g N pub χ) D - score (GSWOneCircular.zero g N pub χ) D| ≤ _
  rw [real_law,zero_law,← expect_sub_distrib]
  exact (abs_expect_le _ _).trans (statistical k χ hd)

end

def Allowed (D : Observers) :=
  ∃ h : ℕ → ℕ, negligible (fun k ↦ ENNReal.ofReal ((1/2:ℝ)^(h k))) ∧
    ∀ᶠ k in atTop, Controls k (h k) (D k)

theorem secure (χ : DigitSlice.Noises) (D : Observers) (hd : Allowed D) :
    DigitSlice.Secure χ D := by
  obtain ⟨h,he,hh⟩ := hd
  refine negligible_of_eventuallyLE ?_ (BitPlane.decay h he)
  filter_upwards [hh] with k hk using ENNReal.ofReal_le_ofReal (finite k (χ k) hk)

theorem family : Operational.Reusable noise ∧ Operational.Reusable fresh ∧
    ∀ D : Observers, Allowed D → DigitSlice.Secure noise D ∧ DigitSlice.Secure fresh D :=
  ⟨Operational.interval_correct,Operational.native_correct,
    fun D h ↦ ⟨secure _ D h,secure _ D h⟩⟩

end FormalProof4FHE.LWE.GSWOneCircular.PlaneSample
