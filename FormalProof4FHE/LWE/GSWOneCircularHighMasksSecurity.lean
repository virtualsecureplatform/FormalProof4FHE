import FormalProof4FHE.LWE.GSWOneCircularLowMasksComparison

/-! # Adaptive questions only about high mask digits of internal products -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HighMasks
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
open VisibleBodies (Fits Access)
open InsideBudget (rows)

open LowMasks (copy paint word low fee)
open VisibleBodies (overlay)
open NativeAux (combined)
open IntervalCover.Circuit.Gates.Decode (unpack)

/-! ## Revealing all but the upper mask digits in a chosen rectangle -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Col" => Fin (count k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Obs" => HelperEntropy.Observation k
local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool
local notation "offer" => ViewObserver k
local notation "test" => liftObserver (native k) (dimension k) (publicSamples k)

local notation "Rows" => Finset (Fin (dimension k))
variable {m d b : ℕ}
local notation "painted" F:arg Z:arg => F ∘ copy k Z

local notation "sel" => Affine.Digits.Splice.select k
local notation "Plan" => Fin (count k) → Bool
local notation "storeY" => StoredParity.Circuit.View k
local notation "yielded" => IntervalCover.Circuit.Gates.Decode.unpack (native k) (publicSamples k)
local notation "inner" => InternalCounts.active k

/-- On the selected entries keep just the low part from y. -/
def fill (T : Rows) (α : Plan) (y X : Obs) : Obs :=
  ((fun i c ↦ if i ∈ T ∧ α c = true then word k (y.1 i c) (X.1 i c) else y.1 i c), y.2)

def ReadsHigh (T : Rows) (α : Plan) (F : Raw) (m d b : ℕ) :=
  ∀ y, GroupReaders.Reads k (F ∘ fill k T α y) m d b

theorem low_fixed (T : Rows) (α : Plan) (y X : Obs) (i : Fin N) (c : Col) :
    low k ((fill k T α y X).1 i c) = low k (y.1 i c) := by
  simp only [fill]
  split
  · apply LowMasks.known
  rfl

theorem first (T : Rows) (α : Plan) (y : Obs) (A : Mask) :
    copy k A ∘ overlay k T α y = fill k T α (copy k A y) := by
  funext X
  refine Prod.ext ?_ rfl
  ext i c
  by_cases he : i ∈ T ∧ α c = true
  · simp only [Function.comp_apply,copy,paint,overlay,fill,he]
    change word k _ _ = word k (word k _ _) _
    conv_rhs => rw [LowMasks.word,LowMasks.known]
    rfl
  simp [copy,paint,overlay,fill,he]

theorem visible {T : Rows} {α : Plan} {F : Raw} (h : ReadsHigh k T α F m d b) (A : Mask) :
    Access k T α (painted F A) m d b := by
  intro y
  rw [Function.comp_assoc,first]
  exact h _

theorem combine (T : Rows) {D : offer} (h : ReadsHigh k T (inner T) (test D) m d b)
    (y : storeY) (A : Mask) :
    MaskSections.Access k T (painted (test (combined k (inner T) D y)) A) m d ((2:ℝ)^b) := by
  let B := (sel (inner T) (A,0) (yielded y)).1
  have he (X : Obs) :
      sel (inner T) (copy k A X) (yielded y) = copy k B (sel (inner T) X (yielded y)) := by
    refine Prod.ext ?_ rfl
    ext i c
    cases hh : inner T c <;>
      simp [copy,paint,B,Affine.Digits.Splice.select,hh,LowMasks.fixed]
  have ht :
      painted (test (combined k (inner T) D y)) A =
      (fun X ↦ (test D ∘ copy k B) (sel (inner T) X (yielded y))) := by
    funext X
    unfold unpack at he
    simp only [Function.comp_apply,liftObserver,NativeAux.combined,NativeAux.combine,unpack,
      readView_storeTranscript,he]
  rw [ht]
  exact VisibleBodies.transform k T _ (visible k h B) _

end

/-! ## Paying only for the upper bits of the selected masks -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Y" => Affine.Body k
local notation "Raw" => HelperEntropy.Observation k → ProbComp Bool
local notation "mid" => NativePublic.run (fresh k)
local notation "phaseOf" => Bits (dimension k) → Affine.Body k
local notation "offer" => ViewObserver k
local notation "test" => liftObserver (native k) (dimension k) (publicSamples k)

local notation "Rows" => Finset (Fin (dimension k))
local notation "out" T:arg => NativeHints.Label k T
local notation "loan" r:arg => ((dimension k:ℝ)+1)^r
variable {m d b : ℕ}
local notation "Δ" s:arg V:arg Z:arg F:arg =>
  |NativePublic.run (fresh k) s (0,V s) F - NativePublic.run (fresh k) s (0,Z s) F|

local notation "allCols" => fun _ : Fin (count k) ↦ true
local notation "inner" => InternalCounts.active k
local notation "cost" => VisibleBodies.bound k

noncomputable def bound := fee k + (cost + fee k)

theorem small : negligible (fun i ↦ ENNReal.ofReal (bound i)) :=
  negligible_ofReal_add LowMasks.fee_small
    (negligible_ofReal_add VisibleBodies.decay LowMasks.fee_small)

theorem direct (hk : 1 ≤ k) (T : Rows) (hf : Fits k T.card m d b 0) {D : offer}
    (ha : ReadsHigh k T (allCols) (test D) m d b) :
    advantage (native k) N (publicSamples k) (fresh k) D ≤ bound k := by
  have hc := VisibleBodies.cap k hf
  rw [pow_zero] at hc
  have hh (V Z : phaseOf) :
      (𝔼 s, Δ s V Z (test D)) ≤ bound k := by
    refine le_trans ?_ (add_le_add (le_refl (fee k)) (add_le_add hc (le_refl (fee k))))
    simpa only [Fintype.card_unit,Nat.cast_one] using
      LowMasks.finite k hk T (fun _ ↦ ()) (fun _ ↦ test D) V Z
        (fun A _ ↦ VisibleBodies.all_columns k (visible k ha A))
  refine (NativeHints.actual_le k D).trans ?_
  have he (s : Ks) (v : Y) : NativeHints.observeBody k D s v = mid s (0,v) (test D) :=
    InsideRows.score_eq k s v D
  simp only [NativeHints.actualGap,NativeHints.observe_body,he]
  apply hh

theorem internal (hk : 1 ≤ k) (r : ℕ) (T : Rows) (hf : Fits k T.card m d b r) {D : offer}
    (ha : ReadsHigh k T (inner T) (test D) m d b) :
    InternalCounts.closeAt k T r D (bound k) := by
  intro C V
  let F : out T × BinaryAux.Image k r → Raw :=
    fun l ↦ test (combined k (inner T) D (V l.1 l.2))
  have ht := LowMasks.finite k hk T (BinaryAux.code C) F (NativeHints.upperPart k T)
    (fun _ ↦ 0) (fun A l ↦ combine k T ha (V l.1 l.2) A)
  have he : (Fintype.card (BinaryAux.Image k r) : ℝ) = loan r := by
    simp [BinaryAux.Image]
  rw [he] at ht
  simp only [InsideRows.score_eq]
  exact ht.trans (add_le_add le_rfl (add_le_add (VisibleBodies.cap k hf) le_rfl))

end

/-! ## Answer budgets after giving away the low part of every mask word -/

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (fresh k) d

local notation "Sets" i:arg => Finset (Fin (dimension i))

local notation "runTest" i:arg D:arg => liftObserver (native i) (dimension i) (publicSamples i) D

open Operational (Reusable Through)
open VisibleBounds (block messages initial)

theorem statistical (D : ∀ i, ViewObserver i)
    (ha : ∀ᶠ i in atTop, ∃ (T : Sets i) (m d b : ℕ), Fits i T.card m d b 0 ∧
      ReadsHigh i T (fun _ ↦ true) (runTest i (D i)) m d b) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine negligible_of_eventuallyLE ?_ small
  filter_upwards [eventually_ge_atTop 1,ha] with i hi hh
  obtain ⟨T,m,d,b,hf,ht⟩ := hh
  exact ENNReal.ofReal_le_ofReal (direct i hi T hf ht)

theorem single (D : ∀ i, ViewObserver i)
    (ha : ∀ᶠ i in atTop, ReadsHigh i Finset.univ (fun _ ↦ true) (runTest i (D i))
      (count i) 1 (messages i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  apply statistical D
  filter_upwards [VisibleBounds.full,ha] with i hi hh
  refine ⟨_,_,_,_,?_,hh⟩
  simpa using hi

theorem security (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P)
    (ha : ∀ᶠ i in atTop, ∃ (T : Sets i) (m d b : ℕ), Fits i T.card m d b (dims (atRoot i)) ∧
      ReadsHigh i T (InternalCounts.active i T) (runTest i (D i)) m d b) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  apply InternalCounts.security dims hd hl P D hD bound small
  filter_upwards [eventually_ge_atTop 1,ha] with i hi hh
  obtain ⟨T,m,d,b,hf,ht⟩ := hh
  refine ⟨T,?_,internal i hi _ T hf ht⟩
  have h := hf.2
  unfold reserve
  unfold VisibleBodies.limit at h
  omega

def Eligible (D : ∀ i, ViewObserver i) :=
  ∀ᶠ i in atTop, ∃ T : Sets i, VisibleBounds.target i ≤ T.card ∧
    ReadsHigh i T (InternalCounts.active i T) (runTest i (D i)) (count i) (block i) (rows i)

theorem combined_family (hl : Hard twoWidths) :
    Reusable fresh ∧ Through fresh 14 ∧
    ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P → Eligible D →
      negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨hr,ht⟩ := PrecisionGates.twoWidths_family hl
  refine ⟨hr,ht,fun P D hD ha ↦ security twoWidths twoWidths_fits hl P D hD ?_⟩
  filter_upwards [VisibleBounds.many,ha] with i hi hh
  obtain ⟨T,ht,he⟩ := hh
  exact ⟨T,_,_,_,⟨hi.1,(VisibleBounds.limit_eq i).le.trans ht⟩,he⟩

theorem fixed (hl : Hard twoWidths) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P)
    (ha : ∀ᶠ i in atTop, ReadsHigh i (initial i) (InternalCounts.active i (initial i))
      (runTest i (D i)) (count i) (block i) (rows i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  apply (combined_family hl).2.2 P D hD
  filter_upwards [VisibleBounds.initial_size,ha] with i hi hh
  exact ⟨initial i,hi.ge,hh⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.HighMasks
