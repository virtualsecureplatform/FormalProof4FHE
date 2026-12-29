import FormalProof4FHE.LWE.GSWOneCircularStoredReflectionAction

/-! # Reflections of genuine stored keys and the circular game -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredReflection
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open ActiveSet (Full)
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (aux rounds)
open PrecisionBudget (span)
open NativeTriangle (gates)

open FreeSet (amount)
open IntervalDepth (observe)

open StoredStar (orient product)
open SignedError (act)
open NativeFlip (retryCost)
open IntervalCover.Circuit.Gates.Decode (unpack)

/-! ## Public reflections compose by symmetric difference -/

section

open scoped symmDiff
section
variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "R" => ZMod (modulus k)
local notation "Rows" => Finset (Fin (dimension k))
local notation "I" => Fin (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "V" => Fin (dimension k) → ZMod (modulus k)
local notation "Col" => Fin (count k)
local notation "gwt" => GSWMixedStoredView.weight (native k) (dimension k) (publicSamples k)
local notation "gshape" => shape (native k) (dimension k) (publicSamples k)
local notation "Layout" => Bits (count k)
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D

theorem zero (a : Layout) (X : Obs) : reflect k a ∅ X = X := by
  have h (c : Col) : pick k a ∅ c = none := by
    cases he : orient (a c) (gshape c) <;> simp [pick,he]
  refine Prod.ext (Matrix.ext fun i c ↦ ?_) (funext fun c ↦ ?_)
  · change act (flag k a ∅ c) (X.1 i c) + column k a ∅ c i = X.1 i c
    simp [column,flag,h,act]
  change act (flag k a ∅ c) (X.2 c) + 0 = X.2 c
  simp [flag,h,act]

theorem compose (a : Layout) (A B : Rows) (X : Obs) :
    reflect k a A (reflect k a B X) = reflect k a (A ∆ B) X := by
  have h (c : Col) (x : R) (v : Option I → R) (hv : v none = 0) :
      act (flag k a A c) (act (flag k a B c) x + v (pick k a B c)) + v (pick k a A c) =
        act (flag k a (A ∆ B) c) x + v (pick k a (A ∆ B) c) := by
    cases he : orient (a c) (gshape c) with
    | none => simp [flag,pick,he,act,hv]
    | some p =>
      obtain ⟨i,j⟩ := p
      by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;>
        simp [flag,pick,he,ha,hb,Finset.mem_symmDiff,act,hv]
  refine Prod.ext (Matrix.ext fun i c ↦ ?_) (funext fun c ↦ ?_)
  · exact h c (X.1 i c) (fun p ↦ (match p with
      | none => 0
      | some j => (Pi.single j (-gwt c) : V)) i) rfl
  exact h c (X.2 c) (fun _ ↦ 0) rfl

theorem twice (a : Layout) (A : Rows) (X : Obs) :
    reflect k a A (reflect k a A X) = X := by
  rw [compose,symmDiff_self]
  exact zero k a X

theorem lifted (a : Layout) (A : Rows) (D : offer) :
    rawTest (alter k a A D) = (rawTest D) ∘ reflect k a A := by
  funext X
  exact saved k a A D X

theorem uniform (a : Layout) (A : Rows) (D : offer) :
    score fair (alter k a A D) = score fair D := by
  rw [ControlRequests.ideal_score,ControlRequests.ideal_score,lifted,score,score]
  apply congrArg ENNReal.toReal
  apply probOutput_congr rfl
  exact evalDist_bind_bijective_uniform_cross _ (reflect k a A).bijective (rawTest D)

end

end

/-! ## Polynomial circuits for the public reflections -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Rows" => Finset (Fin (dimension k))
local notation "M" => count k
local notation "Layout" => Bits (count k)
local notation "save" => storeTranscript (native k) (n := dimension k) (p := publicSamples k)
local notation "readRaw" => unpack (native k) (publicSamples k) (n := dimension k)
local notation "unitCost" => scaleCost (width k) + adder (width k)
local notation "View" => StoredParity.Circuit.View k

theorem built (a : Layout) (A : Rows) :
    BatchSize wire W (fun X : View ↦ reflect k a A (readRaw X)) unitCost := by
  have h := NativeHints.load_size k
  constructor
  · intro i c
    exact SignedError.word (h.mask i c) (flag k a A c) ((push k a A).1 i c)
  intro c
  exact SignedError.word (h.body c) (flag k a A c) ((push k a A).2 c)

theorem gates (a : Layout) (A : Rows) (P : Polynomial ℕ) {D : offer}
    (hf : Mixture wire D (P.eval k)) :
    Mixture wire (alter k a A D) ((NativeMirror.budget P).eval k) := by
  let X := fun Z : View ↦ reflect k a A (readRaw Z)
  let G := fun Z ↦ save (X Z)
  have he : pull G wire = pull X (HelperEntropy.signals k) := by
    unfold StoredParity.Circuit.wires stored pull G HelperEntropy.signals
    rw [Set.image_image]
    simp only [Function.comp_def,readView_storeTranscript]
  have hg : Builds wire (pull G wire) ((N+1)*M*W*unitCost) := by
    rw [he]
    exact bundle (built k a A)
  rw [NativeMirror.budget_eval]
  refine IntervalCover.Circuit.Gates.Decode.budget (NativeCoupled.compose G hg hf)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _)
  unfold NativeMirror.word
  omega

end

/-! ## A public experiment on genuine keys with an ordinary LWE reference -/

section
variable (k : ℕ)
local notation "m" => amount k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "µ" => noise k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (noise k)
local notation "Rows" => Finset (Fin (dimension k))
local notation "Ks" => Bits (dimension k)
local notation "regular" => OuterLWE.Secure FreeSet.index aux
local notation "Layout" => Bits (count k)
local notation "r" => rounds k
local notation "L" => span k
local notation "T₀" => StoredStar.sets k

noncomputable def fixed (a : Layout) (A : Rows) (D : offer) (s : Ks) :=
  observe k µ (alter k a A D) s (sig s)

theorem close (a : Layout) (A : Rows) (D : offer) (s : Ks) :
    |fixed k a A D s - observe k µ D s (product k a (FreshSphere.flip s A) s)| ≤
      retryCost k := by
  unfold fixed IntervalDepth.observe
  rw [lifted,← response]
  exact finite k _ _ _ _ _

theorem genuine (a : Layout) (A : Rows) (D : offer) :
    score realView (alter k a A D) = 𝔼 s, fixed k a A D s := by
  simp only [IntervalDepth.real_law,IntervalDepth.real_signal,fixed]

theorem reference (a : Layout) (A : Rows) (D : offer) :
    |score realView (alter k a A D) - score fair D| ≤ StoredStar.bias k a D A + retryCost k := by
  rw [add_comm]
  refine (abs_sub_le _ (StoredStar.rate k a D A) _).trans
    (add_le_add ?_ (StoredStar.reference k a D A))
  rw [genuine,StoredStar.rate,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  exact Finset.expect_le Finset.univ_nonempty (fun s _ ↦ close k a A D s)

theorem sphere {b : ℕ} {δ : ℝ} (hb : StoredStar.Bound k b δ) (hr : 1 ≤ r) (hs : m ≤ L)
    (a : Layout) {D : offer} (hf : Mixture wire D b) :
    (𝔼 A ∈ T₀, |score realView (alter k a A D) - score fair D|) ≤ δ + retryCost k := by
  have hn := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) (StoredStar.many k hr hs))
  refine (Finset.expect_le_expect (s := T₀) (fun A _ ↦ reference k a A D)).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_const hn]
  exact add_le_add_left (StoredStar.spherical k hb hr hs a hf) _

noncomputable def difference (a : Layout) (D : offer) :=
  |score realView D - 𝔼 A ∈ T₀, score realView (alter k a A D)|

theorem compare {b : ℕ} {δ : ℝ} (hb : StoredStar.Bound k b δ) (hr : 1 ≤ r) (hs : m ≤ L)
    (a : Layout) {D : offer} (hf : Mixture wire D b) :
    |(adv) D - difference k a D| ≤ IntervalTriangle.baseline k D + (δ + retryCost k) := by
  have hn := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) (StoredStar.many k hr hs))
  have hp : |(𝔼 A ∈ T₀, score realView (alter k a A D)) - score fair D| ≤ δ + retryCost k := by
    conv_lhs => rw [← Finset.expect_const hn (score fair D),← Finset.expect_sub_distrib]
    exact (Finset.abs_expect_le _ _).trans (sphere k hb hr hs a hf)
  unfold difference advantage score
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact (abs_sub_le _ (score fair D) _).trans
    (add_le_add (le_refl (IntervalTriangle.baseline k D)) ((abs_sub_comm _ _).le.trans hp))

end

section
local notation "regular" => OuterLWE.Secure FreeSet.index aux

theorem comparison (hl : regular) (a : StoredStar.Choices) (P : Polynomial ℕ)
    (F : Observers) (hf : Small F P) :
    DigitSlice.Secure noise F ↔
      negligible (fun i ↦ ENNReal.ofReal (difference i (a i) (F i))) := by
  obtain ⟨δ,hd,hc⟩ := StoredStar.uniform hl P
  refine ActiveSet.negligible_iff (negligible_ofReal_add
    (IntervalTriangle.zero_private hl P F hf) (negligible_ofReal_add hd NativeFlip.retry_small)) ?_
  filter_upwards [FreeSet.ready,FreeSet.sparsity 1] with i hi hs
  exact compare i (hc i) hi.2.1 (by simpa using hs) _ (hf i)

theorem full_iff (hl : regular) (a : StoredStar.Choices) : Full ↔
    ∀ (P : Polynomial ℕ) (F : Observers), Small F P →
      negligible (fun i ↦ ENNReal.ofReal (difference i (a i) (F i))) :=
  ⟨fun h P F hf ↦ (comparison hl a P F hf).mp (h P F hf),
    fun h P F hf ↦ (comparison hl a P F hf).mpr (h P F hf)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.StoredReflection
