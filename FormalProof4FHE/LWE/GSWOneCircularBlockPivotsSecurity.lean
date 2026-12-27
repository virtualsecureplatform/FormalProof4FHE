import FormalProof4FHE.LWE.GSWOneCircularBlockSelectionSecurity

/-! # Selecting one unread pivot row for a block of the fresh key -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.BlockPivots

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

open HiddenEntries (Affected miss Flags cost Partial)
open IntervalBits (mass frame Covered Idle negative digit bump)
open AdaptiveOmission (unit rate sample)

open OmissionTests (Public compare outside)

open BlockCertificates (Certificate mean pool hitRate Eligible)

open BlockSelection (Valid StableOn Selector Found missing)
open IntervalCover.Circuit.Gates.Validation (every)

/-! ## Selecting the first reported position whose secret bit is one -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Pos" => Fin (dimension k)
local notation "View" => StoredParity.Circuit.View k

local notation "Bad" => Bits (dimension k) → StoredParity.Circuit.View k → Bool

local notation "ListAt" => StoredParity.Circuit.View k → Finset (Fin (dimension k))
local notation "Blocks" => Fin (dimension k) → Finset (Fin (dimension k))

noncomputable def first (L : ListAt) (i : Pos) : Bad :=
  fun s x ↦ decide (i ∈ L x ∧ s i = true ∧ ∀ j ∈ L x, s j = true → i ≤ j)

theorem first_iff (L : ListAt) (i : Pos) (s : Ks) (x : View) :
    first k L i s x = true ↔ i ∈ L x ∧ s i = true ∧ ∀ j ∈ L x, s j = true → i ≤ j := by
  simp only [first,decide_eq_true_eq]

theorem unique (L : ListAt) : BlockSelection.Unique k (first k L) := by
  intro s x i j hi hj
  obtain ⟨hi,hs,h⟩ := (first_iff k L i s x).mp hi
  obtain ⟨hj,ht,h'⟩ := (first_iff k L j s x).mp hj
  exact le_antisymm (h _ hj ht) (h' _ hi hs)

theorem exists_first (L : ListAt) (s : Ks) (x : View) (i : Pos) (hi : i ∈ L x)
    (hs : s i = true) : Found k (first k L) s x := by
  let V := (L x).filter (fun j ↦ s j = true)
  have hv : V.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,hs⟩⟩
  obtain ⟨j,hj,he⟩ := Finset.exists_min_image V id hv
  obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
  exact ⟨j,(first_iff k L j s x).mpr ⟨hj,hj',fun _ h h' ↦ he _ (Finset.mem_filter.mpr ⟨h,h'⟩)⟩⟩

theorem missed (L : ListAt) (x : View) :
    (𝔼 s, missing k (first k L) s x) ≤ (1/2:ℝ)^(L x).card := by
  let p := fun s ↦ decide (¬ Found k (first k L) s x)
  refine le_trans ?_ (HiddenEntries.absent (L x) p (h := (L x).card) ?_)
  · apply le_of_eq
    refine Finset.expect_congr rfl fun s _ ↦ ?_
    by_cases hs : Found k (first k L) s x <;> simp [missing,p,hs]
  intro s hs
  have hn : ¬ Found k (first k L) s x := of_decide_eq_true hs
  exact ⟨le_rfl,fun i hi he ↦ hn (exists_first k L s x i hi he)⟩

/-- When i is a candidate, no earlier candidate belongs to i's hidden block. -/
def Ordered (T : Blocks) (L : ListAt) :=
  ∀ x i, i ∈ L x → ∀ j ∈ L x, j ≤ i → j ∉ T i

theorem outside_block {L : ListAt} {T : Blocks} (ho : Ordered k T L) (i : Pos) :
    Public k (T i) (first k L i) := by
  intro s t h
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [first_iff,first_iff]
  by_cases hi : i ∈ L x
  · rw [h i (ho _ i hi _ hi le_rfl)]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    rcases le_total j i with he|he
    · rw [h j (ho _ i hi _ hj he)]
    simp [he]
  simp [hi]

end

/-! ## Circuit for selection and stability of a chosen row -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Pub" => publicSamples k
local notation "Pos" => Fin (dimension k)
local notation "View" => StoredParity.Circuit.View k
local notation "save" => storeTranscript (native k) (n := N) (p := Pub)

local notation "row" => publicColumn (native k) (n := N) (p := Pub)

local notation "ListAt" => StoredParity.Circuit.View k → Finset (Fin (dimension k))
local notation "Blocks" => Fin (dimension k) → Finset (Fin (dimension k))

def Reports (L : ListAt) (b : ℕ) := ∀ i, Builds wire {fun x ↦ decide (i ∈ L x)} b

def costAt (b : ℕ) := (b+0+1) + N * (b+0+1+1) + 1

theorem gate {L : ListAt} {b : ℕ} (h : Reports k L b) (s : Ks) (i : Pos) :
    Builds wire {first k L i s} (costAt k b) := by
  let f (j : Pos) (x : View) := j ∈ L x → s j = true → i ≤ j
  have hf (j : Pos) : Builds wire {fun x ↦ decide (f j x)} (b+0+1) := by
    convert combine (h j) (.constant _ (decide (s j = true → i ≤ j)))
      (fun u v ↦ (!u) || v) using 1
    congr 1
    funext x
    by_cases he : j ∈ L x <;> simp [f,he]
  have ha := every f hf
  rw [Fintype.card_fin] at ha
  unfold costAt
  convert combine (combine (h i) (.constant _ (s i)) (· && ·)) ha (· && ·) using 1
  congr 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [first_iff,f,and_assoc]

/-- On any input where i is a candidate it suffices to leave that
one row unread at the affected bits for block i. -/
def Unused (T : Blocks) (L : ListAt) (D : offer) :=
  ∀ i c t, Affected k (T i) c t → ∀ X, digit k X (some i) c t.val = false →
    let X' := X + bump k (some i) c t.val
    i ∈ L (save X) ∨ i ∈ L (save X') →
      L (save X') = L (save X) ∧ test k D X' = test k D X

theorem stable {L : ListAt} {T : Blocks} {D : offer} (hu : Unused k T L D) (i : Pos) :
    StableOn k (T i) (first k L i) D := by
  intro s c t ht
  by_cases hs : s i = true
  · refine ⟨some i,hs,?_⟩
    intro X hx X' he
    have hm : i ∈ L (save X) ∨ i ∈ L (save X') :=
      he.imp (fun h ↦ ((first_iff k L i s _).mp h).1) (fun h ↦ ((first_iff k L i s _).mp h).1)
    obtain ⟨hl,hd⟩ := hu _ _ _ ht _ hx hm
    refine ⟨?_,hd⟩
    change L (save X') = L (save X) at hl
    simp only [first,hl]
  refine ⟨none,trivial,?_⟩
  intro X hx X' he
  simp [first_iff,hs] at he

end

/-! ## Fresh security when each candidate leaves one designated mask row unused -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "Pos" => Fin (dimension k)
local notation "View" => StoredParity.Circuit.View k

local notation "ListAt" => StoredParity.Circuit.View k → Finset (Fin (dimension k))
local notation "Blocks" => Fin (dimension k) → Finset (Fin (dimension k))

def Access (D : offer) (d b h : ℕ) :=
  ∃ (T : Blocks) (L : ListAt), (∀ i, d ≤ (T i).card) ∧ Reports k L b ∧
    Ordered k T L ∧ Unused k T L D ∧ ∀ x, h ≤ (L x).card

theorem selection {D : offer} {d b h : ℕ} (hx : Access k D d b h) :
    Selector k D d (costAt k b) N ((1/2:ℝ)^h) := by
  obtain ⟨T,L,ht,hl,ho,hu,hh⟩ := hx
  refine ⟨Pos,inferInstance,T,first k L,(Fintype.card_fin _).le,unique k L,?_,?_⟩
  · exact fun i ↦ ⟨ht i,outside_block k ho i,fun s ↦ gate k hl s i,stable k hu i⟩
  apply BlockCertificates.uniform
  exact fun x ↦ (missed k L x).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hh x))

end

section

noncomputable def cost (B : Polynomial ℕ) := B + 1 + size * (B+1+1) + 1

theorem cost_eval (i : ℕ) (B : Polynomial ℕ) : (cost B).eval i = costAt i (B.eval i) := by
  simp only [cost,costAt,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,size_eq,add_zero]

theorem security (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i) (hl : Hard dims)
    (P B : Polynomial ℕ) (u : ℕ → ℕ) (hu : negligible (fun i ↦ ENNReal.ofReal ((1/2:ℝ)^(u i))))
    (D : ∀ i, ViewObserver i) (hD : Small D P)
    (hc : ∀ᶠ i in atTop, Access i (D i) (dims (atRoot i)) (B.eval i) (u i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply BlockSelection.security dims hd hl P (cost B) size hu D hD
  filter_upwards [hc] with i hi
  rw [cost_eval,size_eq]
  exact selection i hi

theorem sparse (hl : Hard twoWidths) (P B : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hD : Small D P)
    (hc : ∀ᶠ i in atTop, Access i (D i) (twoWidths (atRoot i)) (B.eval i) (IntervalBits.band i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) :=
  security twoWidths twoWidths_fits hl P B _ IntervalBits.decay D hD hc

end

end FormalProof4FHE.LWE.GSWOneCircular.BlockPivots
