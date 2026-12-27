import FormalProof4FHE.LWE.GSWOneCircularShiftBoundsSecurity

/-! # Testing the two possible values of each changed mask word -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.ShiftBounds

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open TFHE.NoiseBounds

open StoredParity.Circuit (Circular)
open NativeHints (genuine_body advantage_eq as_message)
open GSWQuadraticPreimage (splitEquiv)
open GSWMixedStoredView
open JointCompression (joint privateAt)
open NativeHints (record adjust body upperPart relevant address Label)
open BoundedMoment
open JointCompression (Close)
open PairBalance (test)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (smaller square_bound)
open NativeHints (penalty)

open NativeDiagonal (probe)
open DigitSlice (layer avg)
open RowColumn (panel rate branch compressed)
open FreshEntropy (atStep before)
open LocalReserve (average total triangle convex selection)

open FreshSphere (flip flip_eq sphere)
open CountTails (balance loss hits radix exponent bits)
open InsideKey (restrict assemble)
open ProjectionTest (Near Private Energy label pooled)

open SparseClique (few supports center encode identity changeGap shift translate)
open HiddenPositions (Choices Enough risk reachNear reachFar)
open PrecisionGates (twoWidths twoWidths_fits)
open FreshSphere (order)

open BlockChoice (countAt cells hint support secret Draw)
open MarkedCells (capacity covers picked hit Pairs)
open SparseFlip (indicator)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (levelRow gadgetBlock signal_product)
open SparseClique (slope direction cross)

open PairRecord (active trim)
open NativeMarks (keep)

open NativeRecord (Records effect put)

open Sketch (accept)
open NativeHints (proxy_body erase_lower)

open NativeBlock (Price Apart)
open AdaptiveOmission (Stable flag)
open IntervalCover.Circuit.Gates.Decode (queryPoly)

open NativeHints (upper_pair upper_public upper_elsewhere internal)
open OmissionTests (Criterion eligible chance)
open ReadGates (work)
open NativeAdaptive (counter)

open OmissionTests (Public)
open AdaptiveOmission (sample rate moved)

/-! ## Two possible values for a mask word and the unchanged response -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Pub" => publicSamples k
local notation "Q" => ZMod (modulus k)
local notation "Pos" => Fin (dimension k)
local notation "Dig" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "obs" => HelperEntropy.Observation k

local notation "set" => Finset (Fin (dimension k))

local notation "z" => (2 : ZMod (modulus k))
local notation "row" => publicColumn (native k) (n := N) (p := Pub)

local notation "high" => NativeHints.upperPart k

open NativeFixedBody (patch inserted)

def Window (T : set) (p : Pos) (D L U : offer) :=
  ∀ (s : Ks) (X : obs),
    test k L X ≤ test k D (X - (patch k p (high T s),0)) ∧
      test k D (X - (patch k p (high T s),0)) ≤ test k U X

theorem empty (T : set) (s : Ks) (hs : ∀ i, s i ≠ true) : high T s = 0 := by
  funext c
  by_contra he
  obtain ⟨i,j,b,hi,hj,hne,_,hc,_⟩ := HiddenEntries.change k T s c he
  rw [hc,upper_pair k T s i j b hi hj hne] at he
  simp [hs i] at he
  exact he rfl

theorem anchor {T : set} {p : Pos} {D L U : offer} (hw : Window k T p D L U) (X : obs) :
    test k L X ≤ test k D X ∧ test k D X ≤ test k U X := by
  have he := hw (fun _ ↦ false) X
  rw [empty k _ _ (fun _ ↦ by decide)] at he
  have hz : patch k p 0 = 0 := by ext i c; simp [patch]
  rw [hz,← Prod.zero_eq_mk,sub_zero] at he
  exact he

theorem holds {T : set} {p : Pos} {D L U : offer} (hw : Window k T p D L U)
    (s : Ks) (hp : s p = true) : Holds k D L U s (high T s) :=
  ⟨_,inserted k p s hp _,fun X ↦ ⟨(anchor k hw X).1,(anchor k hw X).2,hw s X⟩⟩

/-- Outside the specified row the stored sample does not change. Within it
each word either stays fixed or increases by one gadget weight. -/
theorem two_values (T : set) (p : Pos) (s : Ks) (X : obs) :
    let X' := X - (patch k p (high T s),0)
    X'.2 = X.2 ∧ (∀ i, i ≠ p → X'.1 i = X.1 i) ∧
    ∀ c, X'.1 p c = X.1 p c ∨
      ∃ (i j : Pos) (b : Dig), i ∈ T ∧ j ∈ T ∧ i ≠ j ∧ cutoff k ≤ b.val ∧
        c = levelRow k (i,j.succ) b ∧ X'.1 p c = X.1 p c + z^b.val := by
  refine ⟨sub_zero _,?_,?_⟩
  · intro i hi
    funext c
    change X.1 i c - (Pi.single p (high T s c) : Pos → Q) i = _
    rw [Pi.single_eq_of_ne hi,sub_zero]
  intro c
  change X.1 p c - (Pi.single p (high T s c) : Pos → Q) p = _ ∨ _
  rw [Pi.single_eq_same]
  by_cases he : high T s c = 0
  · left
    rw [he,sub_zero]
  obtain ⟨i,j,b,hi,hj,hne,hl,hc,hb⟩ := HiddenEntries.change k T s c he
  right
  refine ⟨i,j,b,hi,hj,hne,hl,hc,?_⟩
  change X.1 p c - (Pi.single p (high T s c) : Pos → Q) p = _
  rw [Pi.single_eq_same,hb,sub_neg_eq_add]

end

/-! ## Selecting an available mask row without reading the reserved secret bits -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Mask" => PlantedMasks.Mask k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "obs" => HelperEntropy.Observation k

local notation "set" => Finset (Fin (dimension k))

local notation "high" => NativeHints.upperPart k

def Available (T V : set) (D : offer) (b : ℕ) (η : ℝ) :=
  ∀ p ∈ V, ∃ L U, Mixture wire L b ∧ Mixture wire U b ∧ Window k T p D L U ∧
    score fair U - score fair L ≤ η

def noneSet (V : set) (s : Ks) := decide (∀ i ∈ V, s i ≠ true)

def below (e : Bool) : offer := fun _ ↦ pure e

theorem constant (e : Bool) (b : ℕ) : Mixture wire (below k e) b :=
  ⟨Unit,inferInstance,fun _ ↦ 1,fun _ _ ↦ e,by simp,by simp,
    fun _ ↦ (Builds.constant _ _).budget (Nat.zero_le _),by simp [below]⟩

theorem fallback (D : offer) (T : set) (s : Ks) :
    Holds k D (below k false) (below k true) s (high T s) := by
  have hx : ∃ A : Mask, binaryEmbed s ᵥ* A = high T s := by
    by_cases hs : ∃ i, s i = true
    · obtain ⟨i,hi⟩ := hs
      exact ⟨_,NativeFixedBody.inserted k i s hi _⟩
    push Not at hs
    refine ⟨0,?_⟩
    rw [empty k _ _ hs,vecMul_zero]
  obtain ⟨A,ha⟩ := hx
  have he (X : obs) : test k (below k false) X = 0 ∧ test k (below k true) X = 1 := by
    simp [test,below]
  refine ⟨A,ha,?_⟩
  intro X
  rw [(he X).1,(he X).2]
  exact ⟨(AdaptiveOmission.unit k D X).1,(AdaptiveOmission.unit k D X).2,
    AdaptiveOmission.unit k D _⟩

theorem cell {T V : set} {D : offer} {b : ℕ} {η : ℝ}
    (ha : Available k T V D b η) (ht : 0 ≤ η) (x : Ks) :
    ∃ L U, Mixture wire L b ∧ Mixture wire U b ∧
      (∀ s, (∀ i ∈ V, s i = x i) → Holds k D L U s (high T s)) ∧
      score fair U - score fair L ≤ η + if noneSet k V x then 1 else 0 := by
  by_cases hx : ∃ i ∈ V, x i = true
  · obtain ⟨i,hi,he⟩ := hx
    obtain ⟨L,U,hl,hu,hw,hg⟩ := ha _ hi
    exact ⟨L,U,hl,hu,fun s hs ↦ holds k hw s ((hs i hi).trans he),
      hg.trans (le_add_of_nonneg_right (by split <;> norm_num))⟩
  push Not at hx
  refine ⟨_,_,constant k false b,constant k true b,fun s _ ↦ fallback k D T s,?_⟩
  have hh : noneSet k V x = true := decide_eq_true hx
  simp [hh,Extrapolate.score,PartialSearch.event,below,expectation_const,ht]

end

/-! ## An ideal comparison using candidate mask rows outside the undisclosed set -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k

local notation "set" => Finset (Fin (dimension k))

def Windows (D : offer) (d b h : ℕ) (η : ℝ) :=
  ∃ T V : set, d ≤ T.card ∧ Disjoint V T ∧ h ≤ V.card ∧ Available k T V D b η

theorem enclosed {D : offer} {d b h : ℕ} {η : ℝ} (hn : 0 ≤ η)
    (hw : Windows k D d b h η) : Enclosed k D d b (η+(1/2:ℝ)^h) := by
  obtain ⟨T,V,ht,hv,hh,ha⟩ := hw
  let f (s : Ks) := fun i ↦ if i ∈ V then s i else false
  have hf : Public k T f := by
    intro s t he
    funext i
    by_cases hi : i ∈ V
    · simp [f,hi,he i (Finset.disjoint_left.mp hv hi)]
    simp [f,hi]
  choose L U hg hu hs he using cell k ha hn
  refine ⟨T,L ∘ f,U ∘ f,?_,?_,?_,?_⟩
  · exact ⟨T,Finset.Subset.refl _,ht,fun s t h' ↦ congrArg L (hf s t h'),fun s ↦ hg (f s)⟩
  · exact ⟨T,Finset.Subset.refl _,ht,fun s t h' ↦ congrArg U (hf s t h'),fun s ↦ hu (f s)⟩
  · exact fun s ↦ hs (f s) s (fun i hi ↦ by simp [f,hi])
  let p := fun s ↦ noneSet k V (f s)
  have hx : (𝔼 s, if p s then (1:ℝ) else 0) ≤ (1/2:ℝ)^h := by
    apply HiddenEntries.absent V p
    intro s h'
    have hy : ∀ i ∈ V, f s i ≠ true := of_decide_eq_true h'
    exact ⟨hh,fun i hi ↦ by simpa only [f,ite_eq_left hi] using hy i hi⟩
  refine le_trans ?_ (add_le_add le_rfl hx)
  rw [← Finset.expect_const Finset.univ_nonempty η (ι := Ks),← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun s _ ↦ he (f s)

end

section

theorem candidates (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i) (hl : Hard dims)
    (P B : Polynomial ℕ) (u : ℕ → ℕ) (hu : negligible (fun i ↦ ENNReal.ofReal ((1/2:ℝ)^(u i))))
    {η : ℕ → ℝ} (hn : ∀ᶠ i in atTop, 0 ≤ η i)
    (hη : negligible (fun i ↦ ENNReal.ofReal (η i)))
    (D : ∀ i, ViewObserver i) (hD : Small D P)
    (hc : ∀ᶠ i in atTop, Windows i (D i) (dims (atRoot i)) (B.eval i) (u i) (η i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply security dims hd hl P B (negligible_ofReal_add hη hu) D hD
  filter_upwards [hn,hc] with i hi hc'
  exact enclosed i hi hc'

theorem sparse (hl : Hard twoWidths) (P B : Polynomial ℕ)
    {η : ℕ → ℝ} (hn : ∀ᶠ i in atTop, 0 ≤ η i)
    (hη : negligible (fun i ↦ ENNReal.ofReal (η i)))
    (D : ∀ i, ViewObserver i) (hD : Small D P)
    (hc : ∀ᶠ i in atTop, Windows i (D i) (twoWidths (atRoot i)) (B.eval i)
      (IntervalBits.band i) (η i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) :=
  candidates twoWidths twoWidths_fits hl P B _ IntervalBits.decay hn hη D hD hc

end

end FormalProof4FHE.LWE.GSWOneCircular.ShiftBounds
