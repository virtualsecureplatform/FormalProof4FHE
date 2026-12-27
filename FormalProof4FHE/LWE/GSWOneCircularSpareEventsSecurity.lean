import FormalProof4FHE.LWE.GSWOneCircularSpareEventsProjection

/-! # Adaptive access to mask and response bits after the same-key public observations -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SpareEvents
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
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open NativeSpan (mass applyRow matrix_kernel)
open NativeMeasure (adjust countAt parity applyBit law)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativeMeasure (Marks Hides self apply_law apply_budget)
open Sketch (accept)
open SquaredBias (expectation_sub)
open NativeOrbit (actual jointly jointly_size agree as_expectation law_eq rotations)
open NativeConditional (gap difference)

open SelectedOrbit (second rotate)
open NativeOrbit (Views key)
open NativePublic (bump)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open IntervalCover.Circuit.Gates.Decode (complement)
open NativeConditional (Secure)

open GSWBinaryRandomization (transformTranscript)
open SparseFlip (randomize)
open ShortOrbit (read invert pair delta change)
open StoredParity.Circuit.Correction.Worst (loss)

open NativePublic (rowMask run pass miss offset)
open NativeShift (shifted)
open NativeMeasure (centered)

open ErasedRows (Off adv)
open IntervalBits (Covered Idle Active digit unitAt)
open NativeHints (penalty)
open FormalProof4FHE.BlockBinary

open Sketch.Rectangle (mix partialScore rawResponse)
open NativeParity (offset_run)

open UniformCover (Free)
open Internal.Shuffle (small_card)
open FreeColumns (Flat fee)

open SpareColumns (Limited Plan Valid Missed Good price miss pieces report risk)
open NativeAux (bits)
open NativeHints (restore)
open LeftoverHash (leftover_hash_lemma)

open FreeColumns (retained)
open SpareColumns (pay piece keep disjoint cover flat paid)
open ProjectedEvents (bill)

/-! ## Comparing the two messages after compressing the auxiliary input -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Label" => Bits (dimension k) → HelperEntropy.Observation k
local notation "uniformView" => GSWOneCircular.ideal (native k) N (publicSamples k)

local notation "Obs" => HelperEntropy.Observation k

local notation "save" => storeTranscript (native k) (n := dimension k) (p := publicSamples k)

local notation "rawTest" => liftObserver (native k) (dimension k) (publicSamples k)

local notation "idealScore" => score ($ᵗ HelperEntropy.Observation k)

variable {h : ℕ}

variable {d : ℕ} {J : Type}
local notation "Drew" => Bits (dimension k) → HelperEntropy.Observation k
local notation "Observer" => NativeAux.Observer k

open Mini.Remix.Roll.Wet (supported)
open NativeAux (draw)
local notation "cap" => Sketch.Rectangle.Envelope.depth k

open NativeAux (decision compressedView)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (gadgetBlock message)
local notation "fixedAt" => StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.difference k

theorem phase (D : offer) (s t : Ks) :
    observe k D s t - score uniformView D =
      centeredAt k s (gadgetBlock k *ᵥ message k t s) (rawTest D) := by
  rw [NativeHints.observe_body,NativeHints.observeBody,NativePublic.ideal_eq]
  let Z : Label := fun _ ↦ (0,gadgetBlock k *ᵥ message k t s)
  exact congrArg (· - idealScore (rawTest D)) (law_eq k Z s D)

theorem marginal (hk : atRoot k ≤ k) (hk' : 1 ≤ k) (hr : ProjectedEvents.Room k h)
    {ε : ℝ} (D : (Obs) → offer) (ht : ∀ y, SpareColumns.Typical k (D y) cap h ε)
    (t : (Ks) → Ks) :
    expectation (draw k hk)
      (fun T ↦ 𝔼 s, |observe k (D (T s)) s (t s) - score uniformView (D (T s))|) ≤ rate k h ε := by
  simp only [phase]
  exact absolute k hk hk' hr D ht (fun s ↦ gadgetBlock k *ᵥ message k (t s) s)

theorem pair_bound (hk : atRoot k ≤ k) (hk' : 1 ≤ k) (hr : ProjectedEvents.Room k h)
    {ε : ℝ} (D : (Obs) → offer) (ht : ∀ y, SpareColumns.Typical k (D y) cap h ε) :
    expectation (draw k hk) (fun T ↦ 𝔼 s, fixedAt (D (T s)) s s) ≤ rate k h ε + rate k h ε := by
  let g (t : (Ks) → Ks) (T : Drew) (s : Ks) :=
    |observe k (D (T s)) s (t s) - score uniformView (D (T s))|
  have he (T : Drew) (s : Ks) :
      fixedAt (D (T s)) s s ≤ g id T s + g (fun _ ↦ blank k) T s := by
    unfold g
    rw [abs_sub_comm (observe k _ _ (blank k))]
    exact abs_sub_le _ _ _
  refine le_trans ?_ (add_le_add (marginal k hk hk' hr D ht id)
    (marginal k hk hk' hr D ht (fun _ ↦ blank k)))
  rw [← expectation_add]
  apply supported
  intro T _
  rw [← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun s _ ↦ he T s

theorem simulated (hk : atRoot k ≤ k) (hk' : 1 ≤ k) (hr : ProjectedEvents.Room k h)
    {ε : ℝ} (z : Obs) (D : Observer) (ht : ∀ y, SpareColumns.Typical k (D y) cap h ε) :
    (𝔼 s, decision k D s (compressedView k hk s z)) ≤ rate k h ε + rate k h ε := by
  refine (Finset.expect_le_expect fun s _ ↦ NativeAux.draw_decision k hk D s z).trans ?_
  rw [← HelperEntropy.exchange]
  exact pair_bound k hk hk' hr (fun x ↦ D (save (x+z))) (fun _ ↦ ht _)

end

/-! ## Keeping every public and affine column and choosing more columns from the input -/

section

open NativeAux (afterAffine SmallBoth second)
open NativeHints (actualGap actual_le)
open Affine.Digits (active)
open Sketch.Rectangle.Envelope (depth)
open IntervalBits (band)

theorem rate_small (h : ℕ → ℕ) (ε : ℕ → ℝ)
    (hp : negligible (fun i ↦ ENNReal.ofReal ((1/2:ℝ)^h i)))
    (he : negligible (fun i ↦ ENNReal.ofReal (ε i))) :
    negligible (fun i ↦ ENNReal.ofReal (rate i (h i) (ε i))) := by
  have ht := DiscreteGaussianTail.half_pow_negligible
  have hh := scaled (rowPolynomial * (Polynomial.X+1)^2) (negligible_ofReal_add he hp)
  simp only [Polynomial.eval_mul,rowPolynomial_eval,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_one] at hh
  refine negligible_ofReal_add (negligible_ofReal_add NativeHints.penalty_small
    (negligible_ofReal_add hh ht)) ?_
  have hf := negligible_ofReal_add (negligible_ofReal_add ht ht) (negligible_ofReal_add ht ht)
  refine negligible_of_le ?_ hf
  intro i
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

theorem auxiliary (hl : Hard dimension) (P : Polynomial ℕ) (h : ℕ → ℕ) (ε : ℕ → ℝ)
    (hh : ∀ᶠ i in atTop, h i ≤ (i+1)^2)
    (hp : negligible (fun i ↦ ENNReal.ofReal ((1/2:ℝ)^h i)))
    (he : negligible (fun i ↦ ENNReal.ofReal (ε i))) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ᶠ i in atTop, ∀ (z : HelperEntropy.Observation i) (D : NativeAux.Observer i),
        SmallBoth i D (P.eval i) →
        (∀ y, SpareColumns.Typical i (D y) (depth i) (h i) (ε i)) →
        NativeAux.gap i z D ≤ δ i := by
  obtain ⟨δ,hd,ht⟩ := NativeAux.transfer hl P
  have hx := rate_small h ε hp he
  refine ⟨_,negligible_ofReal_add (negligible_ofReal_add hd hd) (negligible_ofReal_add hx hx),?_⟩
  filter_upwards [ht,Mini.Remix.smaller,ProjectedEvents.available,hh,eventually_ge_atTop 1]
    with i hi hk hr ho hi'
  intro z D hD ha
  have h₁ := hi hk (fun _ ↦ z) (fun s ↦ second i D s s) (fun s ↦ hD.2 s s)
  have h₂ := hi hk (fun _ ↦ z) (fun s ↦ second i D s (blank i)) (fun s ↦ hD.2 s (blank i))
  refine le_trans ?_ (add_le_add (add_le_add h₁ h₂) (simulated i hk hi' (hr _ ho) z D ha))
  rw [← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun _ _ ↦ NativeAux.four_terms _ _ _ _

theorem conditional (hl : Hard dimension) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hd : Small D P) (h : ℕ → ℕ) (ε : ℕ → ℝ)
    (hh : ∀ᶠ i in atTop, h i ≤ (i+1)^2)
    (hp : negligible (fun i ↦ ENNReal.ofReal ((1/2:ℝ)^h i)))
    (he : negligible (fun i ↦ ENNReal.ofReal (ε i)))
    (ha : ∀ᶠ i in atTop, ∀ y,
      SpareColumns.Typical i (afterAffine i (D i) y) (depth i) (h i) (ε i)) :
    negligible (fun i ↦ ENNReal.ofReal (actualGap i (D i))) := by
  obtain ⟨δ,hs,ht⟩ := auxiliary hl P h ε hh hp he
  obtain ⟨η,hn,hu⟩ := NativeHints.affine_messages hl P
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hs hn)
  filter_upwards [ht,hu,ha,OppositePlant.room] with i hi hm hv hr
  have hw : Fintype.card Unit ≤ 2^OppositePlant.allowance i := by
    rw [Fintype.card_unit]
    exact Nat.one_le_two_pow
  have hx := hi (-(Affine.genuine i).1,0) (afterAffine i (D i))
    (NativeAux.combined_small i _ _ (hd i)) hv
  have hy := hm Unit (PairTranslation.fits i hr hw) (fun _ ↦ ())
    (fun _ ↦ NativeAux.affineColumns i (active i) (Affine.genuine i).1)
    (fun _ ↦ 0) (fun _ ↦ D i) (fun _ ↦ hd i)
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (add_le_add hx hy)
  simp only [NativeAux.gap,NativeAux.after_actual,add_zero,← Finset.expect_add_distrib,actualGap]
  exact Finset.expect_le_expect fun _ _ ↦ abs_sub_le _ _ _

theorem original (hl : Hard dimension) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hd : Small D P)
    (ha : ∀ᶠ i in atTop, ∀ y,
      SpareColumns.Access i (afterAffine i (D i) y) (depth i) (band i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (actual_le i _))
    (conditional hl P D hd band (fun _ ↦ 0) ?_ IntervalBits.decay ?_ ?_)
  · filter_upwards [IntervalBits.band_small 1] with i hi
    rw [pow_one] at hi
    exact hi.trans ((Nat.le_succ i).trans (Nat.le_self_pow (by decide) _))
  · simp only [ENNReal.ofReal_zero]
    exact negligible_zero
  exact ha.mono fun i hi y ↦ SpareColumns.typical i (hi y)

end

end FormalProof4FHE.LWE.GSWOneCircular.SpareEvents
