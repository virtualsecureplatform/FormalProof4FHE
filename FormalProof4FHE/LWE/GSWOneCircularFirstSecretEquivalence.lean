import FormalProof4FHE.LWE.GSWOneCircularSingleOrbitSecurity

/-! # One-bit conditional distributions of the whole original fresh GSW key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FirstSecret
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open NativeParity (toggle_at toggle_ne toggle_inv)
open NativeOrbit (jointly jointly_size)

/-! ## Conditioning a uniform binary key on one bit -/

section

variable {n : ℕ}
local notation "K" => Bits n
local notation "Pos" => Fin n

def polarity (i : Pos) (s : K) : ℝ := if s i then -1 else 1

theorem unit (i : Pos) (s : K) : |polarity i s| = 1 := by
  cases h : s i <;> simp [polarity,h]

noncomputable def bias (i : Pos) (h : K → ℝ) := 𝔼 s, polarity i s * h s

noncomputable def slice (i : Pos) (a : Bool) (h : K → ℝ) :=
  𝔼 s : K, h (Function.update s i a)

theorem balanced (i : Pos) (h : K → ℝ) :
    slice i false h - slice i true h = bias i h + bias i h := by
  have he : bias i h = 𝔼 s, polarity i (NativeParity.toggle i s) * h (NativeParity.toggle i s) :=
    (Fintype.expect_equiv ((toggle_inv i).toPerm _) _
      (fun s ↦ polarity i s * h s) (fun _ ↦ rfl)).symm
  conv_rhs => rhs; rw [he]
  rw [slice,slice,bias,← Finset.expect_add_distrib,← Finset.expect_sub_distrib]
  apply Finset.expect_congr rfl
  intro s _
  have ht : NativeParity.toggle i s = Function.update s i (!(s i)) := by
    funext j
    by_cases hj : j = i
    · subst j; simp [toggle_at]
    simp [toggle_ne hj,hj]
  have hs : Function.update s i (s i) = s := Function.update_eq_self _ _
  cases hx : s i
  · rw [hx] at hs ht
    simp [polarity,hx,hs,ht,sub_eq_add_neg]
  rw [hx] at hs ht
  simp [polarity,hx,hs,ht,sub_eq_add_neg,add_comm]

theorem change (i : Pos) (f g : K → ℝ) {e : ℝ} (h : ∀ s, |f s - g s| ≤ e) :
    |bias i f - bias i g| ≤ e := by
  refine NativeBias.uniform_average _ _ fun s ↦ ?_
  rw [← mul_sub,abs_mul,unit,one_mul]
  exact h s

theorem constant (i : Pos) (c : ℝ) : bias i (fun _ ↦ c) = 0 := by
  have h := balanced i (fun _ ↦ c)
  rw [slice,slice,sub_self] at h
  linarith only [h]

theorem centered (i : Pos) (h : K → ℝ) (c : ℝ) :
    |bias i h| ≤ 𝔼 s, |h s - c| := by
  calc
    _ = |bias i h - bias i (fun _ ↦ c)| := by rw [constant,sub_zero]
    _ ≤ _ := by
      rw [bias,bias,← Finset.expect_sub_distrib]
      refine (Finset.abs_expect_le _ _).trans ?_
      refine Finset.expect_le_expect fun s _ ↦ ?_
      rw [← mul_sub,abs_mul,unit,one_mul]

end

/-! ## Security of the whole fresh key from hiding one prescribed binary coordinate -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Pos" => Fin (dimension k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "emptyMask" => (fun _ : Fin (dimension k) ↦ false)
local notation "one" => ShortOrbit.single k
local notation "mark" => NativeMeasure.self k
local notation "full" => NativeOrbit.key k

noncomputable def genuine (D : offer) (s : Ks) := observe k D s s

theorem key_score (D : offer) (s : Ks) :
    score (full s) D = genuine k D s :=
  (NativeHints.as_message k D s s).symm

theorem genuine_law (D : offer) (s : Ks) :
    genuine k D s = NativeMeasure.law k mark s D :=
  (key_score k D s).symm.trans (NativeOrbit.law_eq k mark s D)

theorem upper (p : Pos) (D : offer) :
    |bias p (genuine k D)| ≤ NativeConditional.gap k mark D := by
  refine (centered p (genuine k D) (score fair D)).trans ?_
  simp only [NativeConditional.gap,NativeConditional.difference,genuine_law,le_refl]

def both (p : Pos) (D : offer) : offer :=
  jointly (ShortOrbit.read k D emptyMask) (ShortOrbit.read k D (one p))

theorem size (p : Pos) (P : Polynomial ℕ) (D : offer) (h : Mixture wire D (P.eval k)) :
    Mixture wire (both k p D) ((queryPoly P + queryPoly P + 1).eval k) := by
  rw [Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_one]
  exact jointly_size (ShortOrbit.read_size k P D h _) (ShortOrbit.read_size k P D h _)

theorem pair (p : Pos) (D : offer) :
    ShortOrbit.pair k full D emptyMask (one p) = bias p (genuine k (both k p D)) := by
  simp only [ShortOrbit.pair,bias,both,ShortOrbit.sign_empty,ShortOrbit.one_sign,one_mul,
    polarity,key_score]

end

section

variable (p : ∀ i, Fin (dimension i))

def Hidden :=
  ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
    negligible (fun i ↦ ENNReal.ofReal |bias (p i) (genuine i (D i))|)

theorem circular_iff (hl : Hard dimension) : Circular ↔ Hidden p := by
  constructor
  · intro hc P D hd
    exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (upper i (p i) (D i)))
      ((NativeConditional.circular_iff hl).mp hc P D hd)
  intro h
  apply SingleOrbit.circular (fun i ↦ ShortOrbit.single i (p i)) hl (fun i ↦ ShortOrbit.active i (p i))
  intro P D hd
  have hx := h (queryPoly P + queryPoly P + 1) (fun i ↦ both i (p i) (D i))
    (fun i ↦ size i (p i) P (D i) (hd i))
  simpa only [pair] using hx

end

/-! ## Passing between a signed mean and the ordinary two-branch game -/

section

variable {n : ℕ → ℕ} (p : ∀ i, Fin (n i)) (h : ∀ i, Bits (n i) → ℝ)

theorem conditional_iff :
    negligible (fun i ↦ ENNReal.ofReal |bias (p i) (h i)|) ↔
    negligible (fun i ↦ ENNReal.ofReal |slice (p i) false (h i) - slice (p i) true (h i)|) := by
  simp only [balanced]
  constructor
  · intro ht
    exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (abs_add_le _ _))
      (negligible_ofReal_add ht ht)
  intro ht
  refine negligible_of_le ?_ ht
  intro i
  apply ENNReal.ofReal_le_ofReal
  rw [← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact le_mul_of_one_le_left (abs_nonneg _) (by norm_num)

theorem close {f g : ℕ → ℝ} (h : negligible (fun i ↦ ENNReal.ofReal |f i - g i|)) :
    negligible (fun i ↦ ENNReal.ofReal |f i|) ↔
    negligible (fun i ↦ ENNReal.ofReal |g i|) := by
  constructor <;> intro ha
  · refine negligible_of_le ?_ (negligible_ofReal_add h ha)
    intro i
    apply ENNReal.ofReal_le_ofReal
    rw [abs_sub_comm]
    simpa only [sub_zero] using abs_sub_le (g i) (f i) 0
  refine negligible_of_le ?_ (negligible_ofReal_add h ha)
  intro i
  apply ENNReal.ofReal_le_ofReal
  simpa only [sub_zero] using abs_sub_le (f i) (g i) 0

end

section

variable (p : ∀ i, Fin (dimension i))

theorem branches (hl : Hard dimension) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal
        |slice (p i) false (genuine i (D i)) - slice (p i) true (genuine i (D i))|) := by
  rw [circular_iff p hl]
  constructor
  · exact fun h P D hd ↦ (conditional_iff p (fun i ↦ genuine i (D i))).mp (h P D hd)
  exact fun h P D hd ↦ (conditional_iff p (fun i ↦ genuine i (D i))).mpr (h P D hd)

end

end FormalProof4FHE.LWE.GSWOneCircular.FirstSecret
