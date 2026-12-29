import FormalProof4FHE.LWE.GSWOneCircularFiberProbeProjection

/-! # A criterion using average approximation on restricted key bits -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FiberProbe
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

open NativeCube (Room)

open FreeSet (aux)
open LabeledProjection (Simulates)

/-! ## Charging the approximation error once in the stored game -/

section

variable {k n u r b h t : ℕ} {ω : ℂ} {η ε : ℝ} {I : Type} [Fintype I] [Nonempty I]
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "µ" => noise k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "N" => dimension k
local notation "w" => width (FreeSet.index k)
local notation "mark" => stamp (native k) (publicSamples k)
local notation "Move" => Bits (dimension k) → HelperEntropy.Observation k

open NativeShift (shifted)
open IntervalDepth (law)
open IntervalFifteen (bias)
open IntervalCover.Circuit.Gates.Decode (queryPoly unpack)

noncomputable def display (F : offer) (Z : Move) (s : Ks) := shifted k F (Z s)

theorem at_view (F : offer) (Z : Move) (s : Ks) (X : Obs) :
    test k (display F Z s) X = test k F (X + Z s) := by
  simp only [display,PairBalance.test,NativeShift.shifted,unpack,readView_storeTranscript]

theorem restore (F : offer) (Z : Move) (s : Ks) :
    value k µ (display F Z s) s 0 = law k µ Z s F := by
  change value k µ _ _ _ = value k µ F s (Z s)
  simp only [OuterLWE.eval,add_zero,at_view]

def Budget (k n u h r b : ℕ) :=
  u ≤ n ∧ n ≤ dimension k ∧
    FiberSwitch.Fits (dimension k) (aux k) n h (width (FreeSet.index k)) ∧
    Room u (r+1) (r+1+1) b (width (FreeSet.index k))

def Within (F : offer) (η : ℝ) :=
  ∃ n u h r b, Budget k n u h r b ∧ Close (display F mark) n u r b η

theorem blank {F : offer} (hd : Close (display F mark) n u r b η) (hn : 0 ≤ η) :
    Close (display F 0) n u r b η := by
  intro ι wi
  obtain ⟨I,hI,hi,σ,hσ,hp,_⟩ := hd ι wi
  refine ⟨I,hI,hi,σ,hσ,hp,fun X ↦ ⟨fun _ _ ↦ test k F X,fun _ ↦ ?_,?_⟩⟩
  · obtain ⟨hh,g⟩ := AdaptiveOmission.unit k F X
    exact NativeCube.dual_mono (NativeCube.dual_constant (by rwa [abs_of_nonneg hh]))
      (one_le_pow₀ (by norm_num))
  simpa only [at_view,Pi.zero_apply,add_zero,sub_self,abs_zero,Finset.expect_const
    Finset.univ_nonempty] using hn

noncomputable def rate (k : ℕ) (ε η : ℝ) :=
  CubeBlock.rate k (ε + η + (dimension k:ℝ) * (1/2:ℝ)^width (FreeSet.index k))

theorem price (hs : Budget k n u h r b) (he : 0 ≤ ε) (hn : 0 ≤ η) :
    2 * (2^(r+1) * FourProbe.cost k
      (ε + (η + ((1/2:ℝ)^w + (1/2:ℝ)^w) + (n:ℝ)*(1/2:ℝ)^w))) ≤ rate k ε η := by
  have hpow : 2^(r+1) ≤ N := by
    have hx := hs.2.2.2
    unfold Room at hx
    exact le_trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans
      (Nat.le_mul_of_pos_right _ (by omega))) (hx.trans (hs.1.trans hs.2.1))
  unfold rate CubeBlock.rate
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine mul_le_mul (by exact_mod_cast hpow) ?_ ?_ (by positivity)
  · have hdiff : (n:ℝ)*(1/2:ℝ)^w ≤ (N:ℝ)*(1/2:ℝ)^w :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hs.2.1) (by positivity)
    unfold FourProbe.cost FourProbe.one
    gcongr _ * (_ * ?_)
    linarith
  unfold FourProbe.cost FourProbe.one IntervalBits.loss Reduction.loss
  positivity

variable (P : Polynomial ℕ) {F : ViewObserver k} (hf : Mixture (wires k) F (P.eval k))
    (hn : 0 ≤ η) (he : 0 ≤ ε)
    (hu : ∀ D : ViewObserver k, Mixture (wires k) D ((queryPoly P).eval k) → Simulates k D ε)

include hf hn he hu in
theorem translated (Z : Move) (hs : Budget k n u h r b)
    (hd : Close (display F Z) n u r b η) : bias k Z F ≤ rate k ε η := by
  have hg (s : Ks) : Mixture wire (display F Z s) ((queryPoly P).eval k) :=
    NativeShift.shifted_gates k P F hf _
  have hx := absolute hd hn hs.2.2.1 hs.2.2.2 he hu hg 0
  simp only [restore] at hx
  simp only [display,NativeShift.shift_ideal] at hx
  exact hx.trans (price hs he hn)

include hf hn he hu in
theorem finite (hd : Within F η) :
    bias k mark F + bias k 0 F ≤ rate k ε η + rate k ε η := by
  obtain ⟨n,u,h,r,b,hs,ha⟩ := hd
  exact add_le_add (translated P hf hn he hu mark hs ha)
    (translated P hf hn he hu 0 hs (blank ha hn))

end

/-! ## Security from averaged approximations on smaller sets of key bits -/

section

open DigitSlice (Observers)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

theorem rate_small {ε η : ℕ → ℝ} (he : negligible (fun i ↦ ENNReal.ofReal (ε i)))
    (hn : negligible (fun i ↦ ENNReal.ofReal (η i))) :
    negligible (fun i ↦ ENNReal.ofReal (rate i (ε i) (η i))) := by
  apply CubeBlock.rate_small
  refine negligible_ofReal_add (negligible_ofReal_add he hn) ?_
  simpa only [size_eq] using! scaled size FreeSet.decay

theorem uniform_rate (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    {η : ℕ → ℝ} (hn : negligible (fun i ↦ ENNReal.ofReal (η i))) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i, 0 ≤ η i → ∀ F : ViewObserver i, Mixture (wires i) F (P.eval i) → Within F (η i) →
        IntervalFifteen.bias i (stamp (native i) (publicSamples i)) F +
          IntervalFifteen.bias i 0 F ≤ ε i := by
  obtain ⟨δ,hd,hu⟩ := LabeledProjection.family hl (queryPoly P)
  have hx := rate_small hd hn
  refine ⟨_,negligible_ofReal_add hx hx,fun i hi _ hf hc ↦ finite P hf hi ?_ (hu i) hc⟩
  exact (abs_nonneg _).trans (hu i _ (ShiftBounds.constant i false _) (fun _ ↦ false) 0)

def Approximate (F : Observers) :=
  ∃ η : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (η i)) ∧
    ∀ᶠ i in atTop, 0 ≤ η i ∧ Within (F i) (η i)

theorem secure (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (F : Observers) (hf : Small F P) (hc : Approximate F) :
    DigitSlice.Secure noise F := by
  obtain ⟨η,hn,ha⟩ := hc
  obtain ⟨ε,he,h⟩ := uniform_rate hl P hn
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [ha] with i hi
  exact ENNReal.ofReal_le_ofReal
    ((IntervalFifteen.compare i (F i)).trans (h i hi.1 _ (hf i) hi.2))

theorem family (hl : OuterLWE.Secure FreeSet.index aux) :
    Operational.Reusable noise ∧
    ∀ (P : Polynomial ℕ) (F : Observers), Small F P → Approximate F →
      DigitSlice.Secure noise F :=
  ⟨Operational.interval_correct,secure hl⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.FiberProbe
