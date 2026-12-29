import FormalProof4FHE.LWE.GSWOneCircularActiveSetGame

/-! # Equivalence of full interval security and stability under a sparse change -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ActiveSet
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open NativePublic (run)
open NativeParity (offset offset_run)
open OuterLWE (value Close)
open IntervalCover (noise)
open IntervalDepth (law real_law zero_law)
open NativeWord (ones penalty penalty_le penalty_large)
open NativeSpread (negBits)
open FreeSet (aux amount)
open DigitSlice (Observers)
open IntervalFifteen (center remainder offset_center price)

/-! ## Comparison with a uniform stored key for unrestricted circuits -/

section

theorem mean {X : Type} [Fintype X] (p : ProbComp X) (f : X → ℝ) (v : ℝ) :
    |expectation p f - v| ≤ expectation p (fun x ↦ |f x - v|) := by
  conv_lhs => rw [← expectation_const p v]
  simp only [expectation,← Finset.sum_sub_distrib,← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum fun _ _ ↦ by rw [abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "view" => StoredParity.Circuit.View k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "S" => StoredParity.Circuit.wires k
local notation "Rows" => Finset (Fin (dimension k))
local notation "signal" => StoredParity.signal (native k) (publicSamples k)
local notation "raw" F:arg => liftObserver (native k) (dimension k) (publicSamples k) F
local notation "pureD" f:arg => fun X ↦ (pure (f X) : ProbComp Bool)
local notation "µ" => noise k
local notation "tiny" => (1/2:ℝ)^k
local notation "D₀" => aux k
local notation "idealView" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)

local notation "m" => FreeSet.amount k
local notation "h₀" => (k+1)^2

noncomputable def rate (ε : ℝ) := max (price k ε) 0 + (tiny + tiny)

theorem finite (hk : FreeSet.Ready k) (F : offer) {ε : ℝ} (hc : Close k µ F D₀ ε) :
    |score (sample k (remove k)) F - score idealView F| ≤ rate k ε := by
  let v := score idealView F
  let f := fun (s : Ks) (A : Rows) ↦ |reduced k F s A - v|
  have hu (s : Ks) : f s ∅ ≤ 1 := by
    have hh : v ∈ Set.Icc (0:ℝ) 1 :=
      ⟨ENNReal.toReal_nonneg,(ENNReal.toReal_mono ENNReal.one_ne_top
        (show Pr[= true | idealView >>= F] ≤ 1 from probOutput_le_one)).trans_eq ENNReal.toReal_one⟩
    have hx : reduced k F s ∅ ∈ Set.Icc (0:ℝ) 1 :=
      NativeParity.run_range µ s (0,signal s - remove k ∅) (raw F)
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ hh.1).trans hx.2,(sub_le_self _ hx.1).trans hh.2⟩
  have hh := cost m h₀ f hu (le_max_right (price k ε) 0)
    (fun t ht ↦ (at_center k hk F hc t ht).trans (le_max_left _ _)) (enough k hk).1 (enough k hk).2
  rw [sample_score]
  change |(𝔼 s, expectation (choose k s) (reduced k F s)) - v| ≤ _
  rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty v,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ((Finset.expect_le_expect ?_).trans hh)
  intro s _
  rw [← chosen]
  exact mean _ _ _

theorem private_view (hk : FreeSet.Ready k) (F : offer) (P : Polynomial ℕ)
    (hf : Mixture S F (P.eval k)) {ε : ℝ}
    (hc : ∀ f : view → Bool, Builds S {f} (P.eval k) → Close k µ (pureD f) D₀ ε) :
    |score (sample k (remove k)) F - score idealView F| ≤ rate k ε := by
  let _ : Fintype (view) := Fintype.ofEquiv _ (encoding g N pub).symm
  obtain ⟨f,hf,hg⟩ := Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.fix _ hf
    (sample k (remove k)) idealView
  exact hg.trans (finite k hk _ (hc f hf))

end

end

/-! ## The modified key and the zero key under the same assumption -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "view" => StoredParity.Circuit.View k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "S" => StoredParity.Circuit.wires k
local notation "pureD" f:arg => fun X ↦ (pure (f X) : ProbComp Bool)
local notation "µ" => noise k
local notation "D₀" => aux k
local notation "idealView" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)
local notation "zeroView" => GSWOneCircular.zero (native k) (dimension k) (publicSamples k) (noise k)

local notation "m" => FreeSet.amount k
local notation "K" => (k+1)

theorem zero_bias (hk : FreeSet.Ready k) (F : offer) {ε : ℝ}
    (hc : Close k µ F D₀ ε) : IntervalFifteen.bias k 0 F ≤ price k ε := by
  let t : Ks := fun _ ↦ false
  let U := holes m t
  have hh : (ones t).card = 0 := by simp [ones,t]
  have hu : K^m ≤ U.card := number k hk t (by
    have hm := enough k hk
    omega)
  have hn : U.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) hu)
  let _ : Nonempty U := hn.to_subtype
  have he (s : Ks) := FreeSet.energy k («S» := U) s
    (fun _ hv ↦ (Finset.mem_powersetCard.mp hv).2) ((FreeSet.capacity k hk.2.1).trans hu)
  rw [← zero_add (price k ε)]
  refine ProjectedBatch.restore k µ he F hc (fun s ↦ law k µ 0 s F) (fun _ ↦ 0) ?_
  intro a
  simp [law,value]

theorem zero_score (hk : FreeSet.Ready k) (F : offer) (P : Polynomial ℕ)
    (hf : Mixture S F (P.eval k)) {ε : ℝ}
    (hc : ∀ f : view → Bool, Builds S {f} (P.eval k) → Close k µ (pureD f) D₀ ε) :
    |score zeroView F - score idealView F| ≤ price k ε := by
  rw [zero_law,← Finset.expect_const (ι := Ks) Finset.univ_nonempty (score idealView F),
    ← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (IntervalFifteen.pure_bound k hf 0
    (fun f hu ↦ zero_bias k hk _ (hc f hu)))

noncomputable def gap (F : offer) :=
  |score realView F - score (sample k (remove k)) F|

noncomputable def charge (ε : ℝ) := rate k ε + price k ε

theorem difference (hk : FreeSet.Ready k) (F : offer) (P : Polynomial ℕ)
    (hf : Mixture S F (P.eval k)) {ε : ℝ}
    (hc : ∀ f : view → Bool, Builds S {f} (P.eval k) → Close k µ (pureD f) D₀ ε) :
    |advantage g N pub µ F - gap k F| ≤ charge k ε := by
  change abs (|score realView F - score zeroView F| -
    |score realView F - score (sample k (remove k)) F|) ≤ _
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left]
  exact (abs_sub_le _ (score idealView F) _).trans
    (add_le_add (private_view k hk F P hf hc)
      ((abs_sub_comm _ _).le.trans (zero_score k hk F P hf hc)))

end

/-! ## An equivalent sparse correction game for all polynomial stored observers -/

section

local notation "regular" => OuterLWE.Secure FreeSet.index aux

def Full := ∀ (P : Polynomial ℕ) (F : Observers), Small F P → DigitSlice.Secure noise F

def Stable := ∀ (P : Polynomial ℕ) (F : Observers), Small F P →
  negligible (fun i ↦ ENNReal.ofReal (gap i (F i)))

theorem negligible_iff {f g δ : ℕ → ℝ} (hd : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (h : ∀ᶠ i in atTop, |f i - g i| ≤ δ i) :
    negligible (fun i ↦ ENNReal.ofReal (f i)) ↔ negligible (fun i ↦ ENNReal.ofReal (g i)) := by
  constructor <;> intro he <;>
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add he hd) <;>
    filter_upwards [h] with i hi <;> apply ENNReal.ofReal_le_ofReal <;>
    rcases abs_le.mp hi with ⟨hl,hu⟩ <;> linarith

theorem rate_small {δ : ℕ → ℝ} (hd : negligible (fun i ↦ ENNReal.ofReal (δ i))) :
    negligible (fun i ↦ ENNReal.ofReal (rate i (δ i))) := by
  have hp := IntervalFifteen.price_small hd
  have hm : negligible (fun i ↦ ENNReal.ofReal (max (price i (δ i)) 0)) := by simpa using hp
  have hh := DiscreteGaussianTail.half_pow_negligible
  exact negligible_ofReal_add hm (negligible_ofReal_add hh hh)

theorem uniform (hl : regular) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ F : ViewObserver i, Mixture (StoredParity.Circuit.wires i) F (P.eval i) →
        |score (sample i (remove i)) F -
          score (GSWOneCircular.ideal (native i) (dimension i) (publicSamples i)) F| ≤ ε i := by
  obtain ⟨δ,hd,h⟩ := OuterLWE.family hl P
  refine ⟨_,rate_small hd,?_⟩
  filter_upwards [FreeSet.ready] with i hi
  exact fun F hf ↦ private_view i hi F P hf (h i)

theorem observer (hl : regular) (P : Polynomial ℕ) (F : Observers) (hf : Small F P) :
    DigitSlice.Secure noise F ↔ negligible (fun i ↦ ENNReal.ofReal (gap i (F i))) := by
  obtain ⟨δ,hd,h⟩ := OuterLWE.family hl P
  unfold DigitSlice.Secure
  refine negligible_iff (negligible_ofReal_add (rate_small hd) (IntervalFifteen.price_small hd)) ?_
  filter_upwards [FreeSet.ready] with i hi
  exact difference i hi (F i) P (hf i) (h i)

theorem full_iff (hl : regular) : Full ↔ Stable :=
  ⟨fun h P F hf ↦ (observer hl P F hf).mp (h P F hf),
    fun h P F hf ↦ (observer hl P F hf).mpr (h P F hf)⟩

theorem all_degrees : Full ↔ ∀ d, Operational.Through noise d :=
  ⟨fun h _ P F _ hf ↦ h P F hf,fun h P F hf ↦ h P.natDegree P F le_rfl hf⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.ActiveSet
