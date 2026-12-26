import FormalProof4FHE.LWE.GSWOneCircularNativePatchSlots

/-! # One independent bit per selected control -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativePatch
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open NativePublic (run)
open NativeParity (offset offset_run)
open NativeMeasure (offset_add law)
open NativeHints (record adjust internal)
open NativeUnit (active)
open IntervalCover.Circuit.Gates.Decode (queryPoly)

/-! ## A square block of mask entries and one coin per control -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "uniformView" => GSWOneCircular.ideal (native k) N pub
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "D" => dimension (atRoot k)
local notation "Cells" => Finset (Fin (dimension k))
local notation "half" => (1/2:ℝ)^k

open NativeBlock (Apart Price Few shortfall)
open NativeUnit (active_moment)
open NativeResize (priced pricing query)
open NativeHints (translated)

def size := 3*(D+k)

theorem rare_bound (A : Cells) (ha : 3*(D + k) ≤ A.card) :
    (𝔼 w : Ks, shortfall k D (active k A w)) ≤ half := by
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (1/2)^(D))
  rw [Finset.expect_mul]
  have hh (w : Ks) : shortfall k D (active k A w) * (1/2:ℝ)^(D) ≤ (1/2:ℝ)^(active k A w).card := by
    unfold shortfall
    split
    next h =>
      rw [one_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    · rw [zero_mul]; positivity
  refine (Finset.expect_le_expect fun w _ ↦ hh w).trans ?_
  rw [active_moment]
  refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) ha).trans ?_
  rw [pow_mul,mul_comm half,← pow_add]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

noncomputable def cost (A : Cells) (d : offer) :=
  𝔼 z, 𝔼 s, |law k (masked k A z) s d - score uniformView d|

theorem fixed_bound (A : Cells) (w : Ks) (P : Polynomial ℕ) {δ : ℝ}
    (hp : Price k (fresh k) D ((queryPoly P).eval k) 1 δ) (hδ : 0 ≤ δ)
    (d : offer) (hd : Mixture S d (P.eval k)) :
    (𝔼 s, |score (translated k s (simulate k A w s)) d - score uniformView d|) ≤
      δ + shortfall k D (active k A w) := by
  have hh : ∀ s, Few k (query k d ∘ simulate k A w) (active k A w) s 1 := by
    intro s
    refine ⟨{NativeBlock.row k (query k d (simulate k A w s))},by simp,fun v hv ↦ ?_⟩
    simp only [Finset.mem_singleton,Function.comp_apply,constant k A w s v hv]
  simpa only [Finset.expect_const Finset.univ_nonempty] using
    priced k P hp hδ d hd _ (fun _ ↦ active k A w) (fun _ _ _ ↦ rfl) hh

theorem finite (A : Cells) (ha : size k ≤ A.card) (P : Polynomial ℕ) {δ : ℝ}
    (hp : Price k (fresh k) D ((queryPoly P).eval k) 1 δ) (hδ : 0 ≤ δ)
    (d : offer) (hd : Mixture S d (P.eval k)) : cost k A d ≤ δ + half := by
  rw [cost,averaged]
  refine (Finset.expect_le_expect fun w _ ↦ fixed_bound k A w P hp hδ d hd).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  exact add_le_add le_rfl (rare_bound k A ha)

theorem secure (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) (A : ∀ i, Finset (Fin (dimension i))) (ha : ∀ᶠ i in atTop, size i ≤ (A i).card) :
    negligible (fun i ↦ ENNReal.ofReal (cost i (A i) (d i))) := by
  obtain ⟨ε,he,h⟩ := pricing hl (queryPoly P) 1
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add he DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [h,ha] with i hi hi'
  rw [Polynomial.eval_one] at hi
  exact ENNReal.ofReal_le_ofReal (finite i (A i) hi' P hi.2 hi.1 _ (hd i))

end

/-! ## The restricted addition on genuine stored keys -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "uniformView" => GSWOneCircular.ideal (native k) N pub
local notation "Cells" => Finset (Fin (dimension k))

open NativeShift (shifted)

def applyTo (A : Cells) (z : Ks) (d : offer) : offer :=
  shifted k d (patch k A (binaryEmbed z))

def sample (A : Cells) : ProbComp (StoredParity.Circuit.View k) := do
  let z ← $ᵗ Ks
  let X ← realView
  return save (IntervalCover.Circuit.Gates.Decode.unpack g pub X + patch k A (binaryEmbed z))

theorem applied (A : Cells) (z : Ks) (d : offer) :
    score realView (applyTo k A z d) = 𝔼 s, law k (masked k A z) s d := by
  rw [← NativeMeasure.real_law]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [applyTo,NativeMeasure.shifted_law,add_comm]
  rfl

theorem sample_score (A : Cells) (d : offer) :
    score (sample k A) d = 𝔼 z, score realView (applyTo k A z d) := by
  simp only [score,sample,applyTo,NativeShift.shifted,bind_assoc,LawfulMonad.pure_bind,
    PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]

theorem sample_bound (A : Cells) (d : offer) :
    |score (sample k A) d - score uniformView d| ≤ cost k A d := by
  simp only [sample_score,applied]
  have hc (v : ℝ) : (𝔼 _ : Ks, v) = v := Finset.expect_const Finset.univ_nonempty v
  have hh (f : Ks → ℝ) (v : ℝ) : (𝔼 x, f x) - v = 𝔼 x, (f x - v) := by
    rw [Finset.expect_sub_distrib,hc]
  rw [hh]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun z _ ↦ ?_)
  rw [hh]
  exact Finset.abs_expect_le _ _

theorem sample_secure (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) (A : ∀ i, Finset (Fin (dimension i))) (ha : ∀ᶠ i in atTop, size i ≤ (A i).card) :
    negligible (fun i ↦ ENNReal.ofReal |score (sample i (A i)) (d i) -
      score (GSWOneCircular.ideal (native i) (dimension i) (publicSamples i)) (d i)|) :=
  negligible_of_le (fun _ ↦ ENNReal.ofReal_le_ofReal (sample_bound _ _ _)) (secure hl P d hd A ha)

theorem size_bound : (size k)^2 ≤ 4608000000 * N := by
  have h : size k ≤ 3 * NativeResize.need k := by
    unfold size NativeResize.need
    nlinarith
  calc
    _ ≤ (3 * NativeResize.need k)^2 := Nat.pow_le_pow_left h _
    _ = 9 * (NativeResize.need k)^2 := by ring
    _ ≤ 9 * (512000000 * N) := Nat.mul_le_mul_left _ (NativeResize.square_need k)
    _ = _ := by ring

theorem fits : ∀ᶠ i in atTop, size i ≤ dimension i := by
  filter_upwards [eventually_ge_atTop 4608000000] with i hi
  have hx : 4608000000 < dimension i := by
    rw [dim_formula]
    have := Nat.le_self_pow (by decide : 5 ≠ 0) (i+1)
    omega
  by_contra! h
  nlinarith [size_bound i]

def first : Cells :=
  Interaction.inside (S := Finset.univ) (Nat.min_le_right (size k) _)

theorem first_card : (first k).card = min (size k) N := by
  rw [first,Interaction.inside_card,Finset.card_univ,Fintype.card_fin]

theorem first_enough : ∀ᶠ i in atTop, size i ≤ (first i).card := by
  filter_upwards [fits] with i hi
  rw [first_card]
  exact le_min le_rfl hi

theorem first_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) :
    negligible (fun i ↦ ENNReal.ofReal |score (sample i (first i)) (d i) -
      score (GSWOneCircular.ideal (native i) (dimension i) (publicSamples i)) (d i)|) :=
  sample_secure hl P d hd first first_enough

end

end FormalProof4FHE.LWE.GSWOneCircular.NativePatch
