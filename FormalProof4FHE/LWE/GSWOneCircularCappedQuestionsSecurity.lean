import FormalProof4FHE.LWE.GSWOneCircularCappedQuestionsPaths

/-! # Rare long discussions on the full stored key with high internal mask digits -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CappedQuestions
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
open Mini.Remix (atRoot)
open PrecisionGates (twoWidths twoWidths_fits)
open FreshEntropy (reserve)
open VisibleBodies (Fits)
open InsideBudget (rows)

open NativeAux (combined)
open IntervalCover.Circuit.Gates.Decode (unpack)
open MaskBounds (Given Sandwich)

open GroupDialogs (Tree Local Count eval)
open FreshFactors (Same Separate)
open HighMasks (fill ReadsHigh)
open GroupReaders (Reads)
open PricedMasks (Rare)

/-! ## Checking the event on the complete stored input -/

section

variable (k : ℕ)
local notation "Obs" => HelperEntropy.Observation k
local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool
local notation "ac" => NativeParity.accept
local notation "offer" => ViewObserver k
local notation "test" => liftObserver (native k) (dimension k) (publicSamples k)
local notation "Rows" => Finset (Fin (dimension k))
local notation "sel" => Affine.Digits.Splice.select k
local notation "allCols" => fun _ : Fin (count k) ↦ true
local notation "Plan" => Fin (count k) → Bool
local notation "View" => StoredParity.Circuit.View k
local notation "read" => IntervalCover.Circuit.Gates.Decode.unpack (native k) (publicSamples k)
local notation "inner" => InternalCounts.active k
variable {m d b g : ℕ}

local notation "event" => HelperEntropy.Observation k → Prop

def AccessAt (T : Rows) (α : Plan) (F : Raw) (E : event) (m d b : ℕ) :=
  ∀ y, Protocol k (F ∘ fill k T α y) (E ∘ fill k T α y) m d b

theorem select (T : Rows) (α : Plan) (y z X : Obs) :
    sel α (fill k T (allCols) y X) z = fill k T α (sel α y z) X := by
  refine Prod.ext ?_ rfl
  ext i c
  cases h : α c <;> simp [Affine.Digits.Splice.select,fill,h]

theorem splice (α : Plan) (D : offer) (z : View) :
    test (combined k α D z) = test D ∘ (fun X ↦ sel α X (read z)) := by
  funext X
  simp only [Function.comp_apply,liftObserver,NativeAux.combined,NativeAux.combine,unpack,
    readView_storeTranscript]

def Covers (G : offer) (E : event) := ∀ X, E X → ac (test G) X = 1

theorem enough (T : Rows) {D G : offer} {E : event} (hg : Covers k G E)
    (ha : AccessAt k T (inner T) (test D) E m d b) :
    UniformFlags.Enough k T D G m d b := by
  intro z
  let p := fun X ↦ sel (inner T) X (read z)
  have hh : Conditional k T (test (combined k (inner T) D z)) (E ∘ p) m d b := by
    intro y
    have he : p ∘ fill k T (allCols) y = fill k T (inner T) (p y) :=
      funext fun X ↦ select k T (inner T) y (read z) X
    rw [splice]
    change Protocol k ((test D ∘ p) ∘ _) ((E ∘ p) ∘ _) _ _ _
    rw [Function.comp_assoc,Function.comp_assoc,he]
    exact ha _
  apply sandwich k hh
  rw [UniformCover.average,splice]
  refine Finset.expect_le_expect fun X _ ↦ ?_
  change (if E (p X) then (1:ℝ) else 0) ≤ ac (test G) (p X)
  by_cases he : E (p X)
  · rw [ite_eq_left he,hg _ he]
  rw [ite_eq_right he]
  exact ENNReal.toReal_nonneg

end

/-! ## Security for occasional long discussions about high mask bits -/

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (fresh k) d

local notation "Sets" i:arg => Finset (Fin (dimension i))

local notation "runTest" i:arg D:arg => liftObserver (native i) (dimension i) (publicSamples i) D

open Operational (Reusable Through)

open VisibleBounds (block)

local notation "Evt" i:arg => HelperEntropy.Observation i → Prop

theorem statistical (D : ∀ i, ViewObserver i) (E : ∀ i, Evt i)
    (he : negligible (fun i ↦ ENNReal.ofReal (chance i (E i))))
    (ha : ∀ᶠ i in atTop, ∃ (T : Sets i) (m d b : ℕ), Fits i T.card m d b 0 ∧
      Conditional i T (runTest i (D i)) (E i) m d b) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  apply MaskBounds.statistical D (fun i ↦ chance i (E i)) he
  filter_upwards [ha] with i hi
  obtain ⟨T,m,d,b,hf,ht⟩ := hi
  exact ⟨T,m,d,b,hf,sandwich i ht le_rfl⟩

theorem single (D : ∀ i, ViewObserver i) (E : ∀ i, Evt i)
    (he : negligible (fun i ↦ ENNReal.ofReal (chance i (E i))))
    (ha : ∀ᶠ i in atTop, Conditional i Finset.univ (runTest i (D i)) (E i)
      (count i) 1 (VisibleBounds.messages i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  apply statistical D E he
  filter_upwards [VisibleBounds.full,ha] with i hi hh
  refine ⟨_,_,_,_,?_,hh⟩
  simpa using hi

theorem security (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P Q : Polynomial ℕ) (D G : ∀ i, ViewObserver i)
    (hD : Small D P) (hG : Small G Q) (hg : Rare G)
    (ht : ∀ᶠ i in atTop, ∃ (T : Sets i) (m d b : ℕ) (E : Evt i),
      Fits i T.card m d b (dims (atRoot i)) ∧ Covers i (G i) E ∧
      AccessAt i T (InternalCounts.active i T) (runTest i (D i)) E m d b) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  apply UniformFlags.security dims hd hl P Q D G hD hG hg
  filter_upwards [ht] with i hi
  obtain ⟨T,m,d,b,E,hf,hg,ha⟩ := hi
  exact ⟨T,m,d,b,hf,enough i T hg ha⟩

def Eligible (D G : ∀ i, ViewObserver i) :=
  ∀ᶠ i in atTop, ∃ (T : Sets i) (E : Evt i),
    VisibleBounds.target i ≤ T.card ∧ Covers i (G i) E ∧
    AccessAt i T (InternalCounts.active i T) (runTest i (D i)) E (count i) (block i) (rows i)

theorem combined_family (hl : Hard twoWidths) :
    Reusable fresh ∧ Through fresh 14 ∧
    ∀ (P Q : Polynomial ℕ) (D G : ∀ i, ViewObserver i), Small D P → Small G Q →
      Rare G → Eligible D G → negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨hr,ht⟩ := PrecisionGates.twoWidths_family hl
  refine ⟨hr,ht,fun P Q D G hD hG hg hh ↦
    security twoWidths twoWidths_fits hl P Q D G hD hG hg ?_⟩
  filter_upwards [VisibleBounds.many,hh] with i hi hs
  obtain ⟨T,E,hT,hc,hw⟩ := hs
  exact ⟨T,_,_,_,E,⟨hi.1,(VisibleBounds.limit_eq i).le.trans hT⟩,hc,hw⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.CappedQuestions
