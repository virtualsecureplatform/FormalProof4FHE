import FormalProof4FHE.LWE.GSWOneCircularDigitEraseAlternation

/-! # Statistical security from signed changes on individual digits -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.DigitErase
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding mass
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW

open DigitSlice (Noises)
open IntervalBits (frame mass out)
open IntervalDepth (law real_law zero_law real_signal)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

/-! ## Uniform error over all vectors of response phases -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Y" => Affine.Body k
local notation "R" => ZMod (modulus k)
local notation "Col" => Fin (count k)
local notation "signal" => StoredParity.signal (native k) (publicSamples k)
local notation "Fun" => HelperEntropy.Observation k → ℝ
local notation "Replies" => Bits (dimension k) → Affine.Body k
local notation "price" h:arg => (1/2:ℝ)^h
local notation "adv" => advantage (native k) (dimension k) (publicSamples k)
local notation "joint" χ:arg => ProbComp.sampleIID (count k) χ
local notation "realView" χ:arg => GSWOneCircular.real (native k) (dimension k) (publicSamples k) χ
local notation "zeroView" χ:arg => GSWOneCircular.zero (native k) (dimension k) (publicSamples k) χ

/-- The phase can vary arbitrarily with the secret. The average over
the independent uniform mask precedes the absolute value. -/
def Limited (F : Fun) (δ : ℝ) :=
  ∀ v : Replies, (𝔼 s, |mass k F s (v s)|) ≤ δ

theorem of_control {F : Fun} {c : Col} {j h : ℕ} (hc : Controlled k F c j h) :
    Limited k F (price h) := mean k hc

theorem zero : Limited k 0 0 := by
  intro v
  simp [mass]

theorem add {F G : Fun} {δ γ : ℝ} (hf : Limited k F δ) (hg : Limited k G γ) :
    Limited k (F+G) (δ+γ) := by
  intro v
  refine le_trans ?_ (add_le_add (hf v) (hg v))
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  simp only [mass,Pi.add_apply,Finset.expect_add_distrib]
  exact abs_add_le _ _

theorem triangle {F G H : Fun} {δ γ : ℝ}
    (hf : Limited k (F-G) δ) (hg : Limited k (G-H) γ) :
    Limited k (F-H) (δ+γ) := by
  simpa only [sub_add_sub_cancel] using add k hf hg

theorem mono {F : Fun} {δ γ : ℝ} (hf : Limited k F δ) (hl : δ ≤ γ) :
    Limited k F γ := fun v ↦ (hf v).trans hl

theorem weighted {ι : Type} [Fintype ι] (F : ι → Fun) (w : ι → ℝ) (δ : ι → ℝ)
    (hf : ∀ i, Limited k (F i) (δ i)) :
    Limited k (fun X ↦ ∑ i, w i * F i X) (∑ i, |w i| * δ i) := by
  intro v
  simp only [mass,Finset.expect_sum_comm,← Finset.mul_expect]
  refine (Finset.expect_le_expect (s := Finset.univ) fun (s : Ks) _ ↦
    Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [Finset.expect_sum_comm,abs_mul,← Finset.mul_expect]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hf i v) (abs_nonneg _)

theorem conditional {F G : Fun} {δ : ℝ} (hf : Limited k (F-G) δ) :
    ∃ e : Ks → ℝ, (𝔼 s, e s) ≤ δ ∧ ∀ s v, |mass k F s v - mass k G s v| ≤ e s := by
  choose v _ hv using fun s ↦ Finset.exists_max_image Finset.univ
    (fun z ↦ |mass k F s z - mass k G s z|) Finset.univ_nonempty
  refine ⟨fun s ↦ |mass k F s (v s) - mass k G s (v s)|,?_,fun s z ↦ hv s z (Finset.mem_univ _)⟩
  simpa only [mass,Pi.sub_apply,Finset.expect_sub_distrib] using hf v

noncomputable def response (χ : ProbComp R) (F : Fun) (s : Ks) (v : Y) :=
  expectation (joint χ) (fun e ↦ mass k F s (v+e))

theorem observed (χ : ProbComp R) (D : offer) (s : Ks) (v : Y) :
    IntervalDepth.observe k χ D s v = response k χ (out k D) s v := by
  rw [IntervalDepth.response_eq,response]
  simp only [mass,frame,out,NativeHints.response,add_assoc]

theorem close {F G : Fun} {δ : ℝ} (hf : Limited k (F-G) δ) (χ : ProbComp R) (v : Replies) :
    (𝔼 s, |response k χ F s (v s) - response k χ G s (v s)|) ≤ δ := by
  obtain ⟨e,he,hh⟩ := conditional k hf
  exact (Finset.expect_le_expect fun s _ ↦
    DigitSlice.expect_bound (joint χ) _ _ fun _ ↦ hh s _).trans he

noncomputable def distance (χ : ProbComp R) (F : Fun) :=
  |(𝔼 s, response k χ F s (signal s)) - 𝔼 s, response k χ F s 0|

theorem game (χ : ProbComp R) (D : offer) :
    adv χ D = distance k χ (out k D) := by
  change |score (realView χ) D - score (zeroView χ) D| = _
  rw [real_law,zero_law]
  have hz (s : Ks) : law k χ 0 s D = IntervalDepth.observe k χ D s 0 := rfl
  simp only [real_signal,hz,observed,distance]

theorem finite {F G : Fun} {δ : ℝ} (hf : Limited k (F-G) δ) (χ : ProbComp R) :
    |distance k χ F - distance k χ G| ≤ δ + δ := by
  unfold distance
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [← Finset.expect_sub_distrib]
    exact (Finset.abs_expect_le _ _).trans (close k hf χ signal)
  rw [← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (close k hf χ (fun _ ↦ 0))

end

/-! ## Summing alternating tests in the two stored key games -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Y" => Affine.Body k
local notation "R" => ZMod (modulus k)
local notation "signal" => StoredParity.signal (native k) (publicSamples k)
local notation "Fun" => HelperEntropy.Observation k → ℝ
local notation "Mask" => PlantedMasks.Mask k
local notation "price" h:arg => (1/2:ℝ)^h
local notation "adv" => advantage (native k) (dimension k) (publicSamples k)
local notation "joint" χ:arg => ProbComp.sampleIID (count k) χ

/-- The remainder may still use all public data and any response
information fixed by the self-key signal. -/
def FixedPart (G : Fun) :=
  ∀ (s : Ks) (A : Mask) (v : Y), G (A,v + signal s) = G (A,v)

theorem fixed {G : Fun} (hg : FixedPart k G) (χ : ProbComp R) : distance k χ G = 0 := by
  have he (s : Ks) : response k χ G s (signal s) = response k χ G s 0 := by
    apply congrArg (expectation (joint χ))
    funext e
    refine Finset.expect_congr rfl fun A _ ↦ ?_
    simp only [frame,zero_add,add_comm (signal s) e,← add_assoc]
    exact hg s A _
  simp only [distance,he,sub_self,abs_zero]

theorem security {D : offer} {G : Fun} {δ : ℝ} (hg : FixedPart k G)
    (hf : Limited k (out k D-G) δ) (χ : ProbComp R) : adv χ D ≤ δ+δ := by
  have he := finite k hf χ
  rw [fixed k hg χ,sub_zero] at he
  rw [game]
  exact (le_abs_self _).trans he

def Expansion (F : Fun) (h : ℕ) (B : ℕ) :=
  ∃ (G : Fun) (_ : FixedPart k G) (ι : Type) (_ : Fintype ι)
    (U : ι → Fun) (w : ι → ℝ),
      F-G = (fun X ↦ ∑ i, w i * U i X) ∧ (∑ i, |w i|) ≤ B ∧
        ∀ i, ∃ c j, Controlled k (U i) c j h

theorem reduced {F : Fun} {h B : ℕ} (he : Expansion k F h B) :
    ∃ G : Fun, FixedPart k G ∧ Limited k (F-G) (B * price h) := by
  obtain ⟨G,hg,ι,hι,U,w,hf,hw,hu⟩ := he
  refine ⟨G,hg,?_⟩
  rw [hf]
  refine mono k (weighted k U w (fun _ ↦ price h) ?_) ?_
  · intro i
    obtain ⟨c,j,hc⟩ := hu i
    exact of_control k hc
  simp only [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hw (by positivity)

theorem expansion (χ : ProbComp R) (D : offer) {h B : ℕ}
    (he : Expansion k (out k D) h B) :
    adv χ D ≤ B * price h + B * price h := by
  obtain ⟨G,hg,hf⟩ := reduced k he
  exact security k hg hf χ

end

abbrev Terms := ∀ i, HelperEntropy.Observation i → ℝ

theorem residue (χ : Noises) (D : Observers) (G : Terms) {δ : ℕ → ℝ}
    (hd : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (hf : ∀ᶠ i in atTop, Limited i (out i (D i)-G i) (δ i)) :
    DigitSlice.Secure χ D ↔ negligible (fun i ↦ ENNReal.ofReal (distance i (χ i) (G i))) := by
  unfold DigitSlice.Secure
  apply ActiveSet.negligible_iff (negligible_ofReal_add hd hd)
  filter_upwards [hf] with i hi
  rw [game]
  exact finite i hi (χ i)

theorem family (χ : Noises) (D : Observers) (P : Polynomial ℕ) (t : ℕ → ℕ)
    (ht : negligible (fun i ↦ ENNReal.ofReal ((1/2:ℝ)^(t i))))
    (hf : ∀ᶠ i in atTop, ∃ G, FixedPart i G ∧
      Limited i (out i (D i)-G) ((↑(P.eval i):ℝ) * (1/2:ℝ)^(t i))) :
    DigitSlice.Secure χ D := by
  have he := scaled P ht
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add he he)
  filter_upwards [hf] with i hi
  obtain ⟨G,hg,h⟩ := hi
  exact ENNReal.ofReal_le_ofReal (security i hg h (χ i))

theorem statistical (χ : Noises) (D : Observers) (P : Polynomial ℕ)
    (hf : ∀ᶠ i in atTop,
      Expansion i (out i (D i)) (width (FreeSet.index i)) (P.eval i)) :
    DigitSlice.Secure χ D := by
  apply family χ D P _ FreeSet.decay
  exact hf.mono fun i hi ↦ reduced i hi

end FormalProof4FHE.LWE.GSWOneCircular.DigitErase
