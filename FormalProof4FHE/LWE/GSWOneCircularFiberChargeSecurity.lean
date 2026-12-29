import FormalProof4FHE.LWE.GSWOneCircularFiberChargeProjection

/-! # Security with a negligible exception rate under uniform observations -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FiberCharge
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open PairBalance (test)
open OuterLWE (value)
open StoredParity.Circuit.Correction
open IntervalCover (noise)
open Extrapolate (score)

open NativeCube (PullsBack Dual)

open BooleanRestriction (Wiring)
open FreeSet (aux)
open OuterLWE (predicted)
open LabeledProjection (Simulates)

/-! ## A stored comparison with a residual test -/

section

variable {k n u r b h t : ℕ} {ω : ℂ} {η ε : ℝ} {I : Type} [Fintype I] [Nonempty I]
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "mark" => stamp (native k) (publicSamples k)
local notation "Move" => Bits (dimension k) → HelperEntropy.Observation k

open NativeShift (shifted)
open IntervalDepth (law)
open IntervalFifteen (bias)
open IntervalCover.Circuit.Gates.Decode (queryPoly unpack)

open FiberProbe (Budget display at_view restore rate price)
variable {B : Bits (dimension k) → HelperEntropy.Observation k → ℝ} {τ : ℝ}

def Within (F : offer) (B : Ks → Obs → ℝ) (η : ℝ) :=
  ∃ n u h r b, Budget k n u h r b ∧ Close (display F mark) B n u r b η

theorem blank {F : offer} (hd : Close (display F mark) B n u r b η)
    (hp : Paid B τ) (hn : 0 ≤ η) :
    Close (display F 0) B n u r b η := by
  intro ι wi
  obtain ⟨I,hI,hi,σ,hσ,hq,_⟩ := hd ι wi
  refine ⟨I,hI,hi,σ,hσ,hq,fun X ↦ ⟨fun _ _ ↦ test k F X,fun _ ↦ ?_,?_⟩⟩
  · obtain ⟨hh,g⟩ := AdaptiveOmission.unit k F X
    exact NativeCube.dual_mono (NativeCube.dual_constant (by rwa [abs_of_nonneg hh]))
      (one_le_pow₀ (by norm_num))
  simp only [at_view,Pi.zero_apply,add_zero,sub_self,abs_zero,
    Finset.expect_const Finset.univ_nonempty]
  exact add_nonneg (Finset.expect_nonneg fun _ _ ↦ hp.1 _ _) hn

variable (P : Polynomial ℕ) {F : ViewObserver k} (hf : Mixture (wires k) F (P.eval k))
    (hn : 0 ≤ η) (he : 0 ≤ ε) (ht : 0 ≤ τ) (hp : Paid B τ)
    (hu : ∀ D : ViewObserver k, Mixture (wires k) D ((queryPoly P).eval k) → Simulates k D ε)

include hf hn he ht hp hu in
theorem translated (Z : Move) (hs : Budget k n u h r b)
    (hd : Close (display F Z) B n u r b η) : bias k Z F ≤ rate k (ε+τ) η := by
  have hg (s : Ks) : Mixture wire (display F Z s) ((queryPoly P).eval k) :=
    NativeShift.shifted_gates k P F hf _
  have hx := absolute hd hn hp hs.2.2.1 hs.2.2.2 ht he hu hg 0
  simp only [restore] at hx
  simp only [display,NativeShift.shift_ideal,← add_assoc ε τ] at hx
  exact hx.trans (price hs (add_nonneg he ht) hn)

include hf hn he ht hp hu in
theorem finite (hd : Within F B η) :
    bias k mark F + bias k 0 F ≤ rate k (ε+τ) η + rate k (ε+τ) η := by
  obtain ⟨n,u,h,r,b,hs,ha⟩ := hd
  exact add_le_add (translated P hf hn he ht hp hu mark hs ha)
    (translated P hf hn he ht hp hu 0 hs (blank ha hp hn))

end

/-! ## Checks with negligible acceptance on uniform stored views -/

section

variable {k n u r b h t : ℕ} {ω : ℂ} {η ε : ℝ} {I : Type} [Fintype I] [Nonempty I]
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "µ" => noise k
local notation "offer" => ViewObserver k
local notation "draw" => OuterLWE.draw k (noise k) (FreeSet.index k) (FreeSet.aux k)
local notation "wire" => StoredParity.Circuit.wires k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "mark" => stamp (native k) (publicSamples k)

open NativeShift (shifted)
open IntervalDepth (law)
open IntervalFifteen (bias)
open IntervalCover.Circuit.Gates.Decode (queryPoly unpack)

open FiberProbe (Budget display at_view restore rate price)
variable {B : Bits (dimension k) → HelperEntropy.Observation k → ℝ} {τ : ℝ}

/-- A second family of readers supplies the charge at the unshifted view. -/
noncomputable def charge (G : Ks → offer) (s : Ks) (X : Obs) := test k (G s) X

noncomputable def ideal (G : Ks → offer) := 𝔼 s, score fair (G s)

theorem pay {G : Ks → offer} {c : ℕ} (he : 0 ≤ ε) (hn : 0 ≤ η)
    (hu : ∀ D : offer, Mixture wire D c → Simulates k D ε)
    (hg : ∀ s, Mixture wire (G s) c)
    (hs : Budget k n u h r b) (hd : FiberProbe.Close G n u r b η) :
    Paid (charge G) (ε + rate k ε η + ideal G) := by
  refine ⟨fun _ _ ↦ (AdaptiveOmission.unit _ _ _).1,fun z ↦ ?_⟩
  have hx := FiberProbe.absolute hd hn hs.2.2.1 hs.2.2.2 he hu hg z
  have hy := hx.trans (price hs he hn)
  let p (s : Ks) := predicted k draw (G s) s z
  let f (s : Ks) := value k µ (G s) s z
  change (𝔼 s, p s) ≤ _
  calc
    _ ≤ 𝔼 s, ((ε + |f s - score fair (G s)|) + score fair (G s)) := by
      apply Finset.expect_le_expect
      intro s _
      have hh : |f s - p s| ≤ ε := hu _ (hg s) _ _
      linarith [neg_le_abs (f s - p s),le_abs_self (f s - score fair (G s))]
    _ ≤ _ := by
      rw [Finset.expect_add_distrib,Finset.expect_add_distrib,
        Finset.expect_const Finset.univ_nonempty]
      exact add_le_add (add_le_add le_rfl hy) le_rfl

theorem constant {F : offer} (hc : Within F B η) (G : offer) :
    ∃ n u h r b, Budget k n u h r b ∧
      FiberProbe.Close (fun _ : Ks ↦ G) n u r b 0 := by
  obtain ⟨n,u,h,r,b,hs,hd⟩ := hc
  refine ⟨n,u,h,r,b,hs,?_⟩
  intro ι wi
  obtain ⟨I,hI,hi,σ,hσ,hp,_⟩ := hd ι wi
  refine ⟨I,hI,hi,σ,hσ,hp,fun X ↦ ⟨fun _ _ ↦ test k G X,fun _ ↦ ?_,?_⟩⟩
  · obtain ⟨hh,g⟩ := AdaptiveOmission.unit k G X
    exact NativeCube.dual_mono (NativeCube.dual_constant (by rwa [abs_of_nonneg hh]))
      (one_le_pow₀ (by norm_num))
  simp

theorem paid_nonneg (hp : Paid B τ) : 0 ≤ τ := by
  refine le_trans ?_ (hp.2 0)
  apply Finset.expect_nonneg
  intro s _
  unfold expectation
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (hp.1 _ _)

def Outside (F G : offer) (η : ℝ) :=
  ∃ n u h r b, Budget k n u h r b ∧
    ∀ ι : Bits n → Ks, Wiring ι →
      ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (σ : I → Bits u → Bits n),
        NativeSlice.Uniform σ ∧ (∀ i, PullsBack (Fin (2^(r+1+1))) (σ i)) ∧
        ∀ X, test k G X < 1 → ∃ J : I → Bits u → ℝ, (∀ i, Dual r (2^b) (J i)) ∧
          (𝔼 i, 𝔼 x, |test k F (X + mark (ι (σ i x))) - J i x|) ≤ η

theorem except {F G : offer} (hd : Outside F G η) (hn : 0 ≤ η) :
    Within F (charge (fun _ ↦ G)) η := by
  obtain ⟨n,u,h,r,b,hs,he⟩ := hd
  refine ⟨n,u,h,r,b,hs,?_⟩
  intro ι wi
  obtain ⟨I,hI,hi,σ,hσ,hp,ha⟩ := he ι wi
  refine ⟨I,hI,hi,σ,hσ,hp,fun X ↦ ?_⟩
  simp only [charge,Finset.expect_const Finset.univ_nonempty,at_view]
  by_cases hh : test k G X < 1
  · obtain ⟨J,hj,hx⟩ := ha X hh
    exact ⟨J,hj,hx.trans (le_add_of_nonneg_left (AdaptiveOmission.unit k G X).1)⟩
  refine ⟨fun _ _ ↦ 0,fun _ ↦ NativeCube.dual_mono (NativeCube.dual_constant
    (by norm_num)) (one_le_pow₀ (by norm_num)),?_⟩
  apply Finset.expect_le Finset.univ_nonempty
  intro i _
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  have hx := AdaptiveOmission.unit k F (X + mark (ι (σ i x)))
  rw [sub_zero,abs_of_nonneg hx.1]
  exact hx.2.trans ((le_of_not_gt hh).trans (le_add_of_nonneg_right hn))

end

/-! ## Measuring the exceptional observations under the uniform distribution -/

section

open DigitSlice (Observers)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open FiberProbe (rate rate_small)

/-- The exceptional test may itself depend on the secret if its
unshifted acceptance admits the indicated dual approximation. -/
theorem secure (hl : OuterLWE.Secure FreeSet.index aux) (P Q : Polynomial ℕ)
    (F : Observers) (hf : Small F P)
    (G : ∀ i, Bits (dimension i) → ViewObserver i)
    (hg : ∀ i s, Mixture (wires i) (G i s) (Q.eval i))
    (hr : negligible (fun i ↦ ENNReal.ofReal (ideal (G i))))
    {η θ : ℕ → ℝ} (hn : negligible (fun i ↦ ENNReal.ofReal (η i)))
    (ht : negligible (fun i ↦ ENNReal.ofReal (θ i)))
    (hc : ∀ᶠ i in atTop, 0 ≤ η i ∧ 0 ≤ θ i ∧ Within (F i) (charge (G i)) (η i) ∧
      ∃ n u h r b, FiberProbe.Budget i n u h r b ∧ FiberProbe.Close (G i) n u r b (θ i)) :
    DigitSlice.Secure noise F := by
  obtain ⟨ε,he,hu⟩ := LabeledProjection.family hl (queryPoly P)
  obtain ⟨δ,hd,hv⟩ := LabeledProjection.family hl Q
  have hx := negligible_ofReal_add (negligible_ofReal_add hd (rate_small hd ht)) hr
  have hy := rate_small (negligible_ofReal_add he hx) hn
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hy hy)
  filter_upwards [hc] with i hi
  obtain ⟨ha,hb,hw,n,u,h,r,b,hs,hq⟩ := hi
  have he₀ := (abs_nonneg _).trans (hu i _ (ShiftBounds.constant i false _) (fun _ ↦ false) 0)
  have hd₀ := (abs_nonneg _).trans (hv i _ (ShiftBounds.constant i false _) (fun _ ↦ false) 0)
  have hp := pay hd₀ hb (hv i) (hg i) hs hq
  exact ENNReal.ofReal_le_ofReal ((IntervalFifteen.compare i (F i)).trans
    (finite P (hf i) ha he₀ (paid_nonneg hp) hp (hu i) hw))

noncomputable def uniformScore (G : Observers) (k : ℕ) :=
  score (GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)) (G k)

theorem rare (hl : OuterLWE.Secure FreeSet.index aux) (P Q : Polynomial ℕ)
    (F G : Observers) (hf : Small F P) (hg : Small G Q)
    (hr : negligible (fun i ↦ ENNReal.ofReal (uniformScore G i)))
    {η : ℕ → ℝ} (hn : negligible (fun i ↦ ENNReal.ofReal (η i)))
    (hc : ∀ᶠ i in atTop, 0 ≤ η i ∧ Outside (F i) (G i) (η i)) :
    DigitSlice.Secure noise F := by
  refine secure hl P Q F hf (fun i _ ↦ G i) (fun i _ ↦ hg i) ?_ hn
    (θ := fun _ ↦ 0) ?_ ?_
  · simpa only [ideal,Finset.expect_const Finset.univ_nonempty,uniformScore] using hr
  · simpa only [ENNReal.ofReal_zero] using
      (show negligible (fun _ : ℕ ↦ (0:ℝ≥0∞)) from negligible_zero)
  filter_upwards [hc] with i hi
  have hh := except hi.2 hi.1
  exact ⟨hi.1,le_rfl,hh,constant hh (G i)⟩

theorem family (hl : OuterLWE.Secure FreeSet.index aux) :
    Operational.Reusable noise ∧
    ∀ (P Q : Polynomial ℕ) (F G : Observers), Small F P → Small G Q →
      negligible (fun i ↦ ENNReal.ofReal (uniformScore G i)) →
      ∀ η : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (η i)) →
        (∀ᶠ i in atTop, 0 ≤ η i ∧ Outside (F i) (G i) (η i)) →
          DigitSlice.Secure noise F :=
  ⟨Operational.interval_correct,fun P Q F G hf hg hr _ ↦ rare hl P Q F G hf hg hr⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.FiberCharge
