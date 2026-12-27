import FormalProof4FHE.LWE.GSWOneCircularBlockCertificatesSecurity

/-! # Disjoint tests that select an undisclosed block from the stored key -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.BlockSelection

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

/-! ## Testing a selected outcome with one more gate -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Pub" => publicSamples k
local notation "obs" => HelperEntropy.Observation k
local notation "View" => StoredParity.Circuit.View k
local notation "save" => storeTranscript (native k) (n := N) (p := Pub)

local notation "Bad" => Bits (dimension k) → StoredParity.Circuit.View k → Bool

local notation "Probe" => Bits (dimension k) → ViewObserver k

def side (e : Bool) (r : ℝ) := if e then r else 1-r

def choose (D : offer) (w₀ : View → Bool) (e : Bool) : offer :=
  fun x ↦ D x >>= fun r ↦ pure (w₀ x && decide (r = e))

theorem value (D : offer) (w₀ : View → Bool) (e : Bool) (x : View) :
    Sketch.accept (choose k D w₀ e x) = if w₀ x then side e (Sketch.accept (D x)) else 0 := by
  have ht := expectation_const (D x) (1:ℝ)
  unfold expectation at ht
  rw [Fintype.sum_bool] at ht
  simp only [mul_one] at ht
  unfold choose Sketch.accept
  rw [PartialSearch.event]
  cases w₀ x <;> cases e <;> simp [side,expectation]
  linarith

theorem chosen {D : offer} {w₀ : View → Bool} {a b : ℕ}
    (hD : Mixture wire D a) (hw : Builds wire {w₀} b) (e : Bool) :
    Mixture wire (choose k D w₀ e) (a+b+1) := by
  obtain ⟨I,hI,p,f,hp,hn,hf,h⟩ := hD
  refine ⟨I,hI,p,fun i x ↦ w₀ x && decide (f i x = e),hp,hn,?_,?_⟩
  · exact fun i ↦ combine (hf i) hw (fun u v ↦ v && decide (u = e))
  intro x
  rw [value,h]
  cases he : w₀ x
  · simp [he,Sketch.accept]
  cases e
  · simp only [ite_true,side,Bool.false_eq_true,ite_false]
    rw [← hn,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases f i x <;> simp [he,Sketch.accept]
  simp [side,he]

def part (D : offer) (F : Bad) (e : Bool) : Probe :=
  fun s ↦ choose k D (F s) e

theorem part_eq (D : offer) (F : Bad) (e : Bool) (s : Ks) (X : obs) :
    test k (part k D F e s) X = if F s (save X) then side e (test k D X) else 0 :=
  value k D (F s) e (save X)

end

/-! ## Accounting for both outcomes on disjoint selections -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "View" => StoredParity.Circuit.View k

local notation "Bad" => Bits (dimension k) → StoredParity.Circuit.View k → Bool

local notation "Density" => Bits (dimension k) → StoredParity.Circuit.View k → ℝ

variable {I : Type} [Fintype I]

omit [Fintype I] in
def Unique (F : I → Bad) :=
  ∀ s x i j, F i s x = true → F j s x = true → i = j

omit [Fintype I] in
def Found (F : I → Bad) (s : Ks) (x : View) := ∃ i, F i s x = true

omit [Fintype I] in
noncomputable def missing (F : I → Bad) : Density :=
  fun s x ↦ if Found k F s x then 0 else 1

theorem pooled_eq (D : offer) (e : Bool) {F : I → Bad} (hu : Unique k F) (s : Ks) (x : View) :
    pool k (fun i ↦ part k D (F i) e) s x =
      if Found k F s x then side e (Sketch.accept (D x)) else 0 := by
  have he (i : I) : hitRate k (part k D (F i) e) s x =
      if F i s x then side e (Sketch.accept (D x)) else 0 := value k D _ _ _
  simp only [pool,he]
  by_cases hx : Found k F s x
  · rw [ite_eq_left hx]
    obtain ⟨i,hi⟩ := hx
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),ite_eq_left hi]
    intro j _ hne
    exact ite_eq_right fun hj ↦ hne (hu s x j i hj hi)
  have h (i : I) : F i s x ≠ true := fun h ↦ hx ⟨i,h⟩
  simp [hx,h]

theorem both (D : offer) {F : I → Bad} (hu : Unique k F) (s : Ks) (x : View) :
    pool k (fun i ↦ part k D (F i) true) s x ≤ Pr[= true | D x].toReal ∧
    pool k (fun i ↦ part k D (F i) false) s x ≤ 1 - Pr[= true | D x].toReal := by
  rw [pooled_eq k D _ hu,pooled_eq k D _ hu]
  by_cases h : Found k F s x
  · simp [h,side,Sketch.accept]
  rw [ite_eq_right h,ite_eq_right h]
  exact ⟨ENNReal.toReal_nonneg,sub_nonneg.mpr
    ((ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one).trans_eq ENNReal.toReal_one)⟩

theorem remainder (D : offer) {F : I → Bad} (hu : Unique k F) :
    (fun s x ↦ 1 - pool k (fun i ↦ part k D (F i) true) s x -
      pool k (fun i ↦ part k D (F i) false) s x) = missing k F := by
  funext s x
  rw [pooled_eq k D _ hu,pooled_eq k D _ hu]
  unfold missing
  split <;> simp [side]

end

/-! ## A separate undisclosed block and a stable decision for each selected event -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Pub" => publicSamples k
local notation "View" => StoredParity.Circuit.View k
local notation "save" => storeTranscript (native k) (n := N) (p := Pub)

local notation "set" => Finset (Fin (dimension k))

local notation "Bad" => Bits (dimension k) → StoredParity.Circuit.View k → Bool

local notation "nullLaw" => fun _ : Bits (dimension k) ↦
  GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)

def StableOn (T : set) (F : Bad) (D : offer) :=
  ∀ (s : Ks) c t, Affected k T c t → ∃ r, IntervalBits.Active k s r ∧
    ∀ X, digit k X r c t.val = false →
      let X' := X + bump k r c t.val
      F s (save X) = true ∨ F s (save X') = true →
        F s (save X') = F s (save X) ∧ test k D X' = test k D X

theorem sum {T : set} {F : Bad} {D : offer} (h : StableOn k T F D) (e : Bool) (s : Ks) :
    HiddenDigits.Sum k T s (test k (part k D F e s)) := by
  refine ⟨Unit,inferInstance,fun _ ↦ test k (part k D F e s),?_,fun _ ↦ by simp⟩
  intro _ c t hc
  obtain ⟨r,hr,he⟩ := h s c t hc
  refine ⟨r,hr,?_⟩
  intro X hx
  simp only [part_eq]
  by_cases hh : F s (save X) = true ∨ F s (save (X + bump k r c t.val)) = true
  · obtain ⟨hf,ht⟩ := he X hx hh
    rw [hf,ht]
  rw [ite_eq_right (not_or.mp hh).2,ite_eq_right (not_or.mp hh).1]

def Valid (T : set) (F : Bad) (D : offer) (d b : ℕ) :=
  d ≤ T.card ∧ Public k T F ∧ (∀ s, Builds wire {F s} b) ∧ StableOn k T F D

theorem eligible_part {T : set} {F : Bad} {D : offer} {a d b : ℕ} (hd : Mixture wire D a)
    (h : Valid k T F D d b) (e : Bool) :
    Eligible k (part k D F e) d (a+b+1) := by
  obtain ⟨ht,hf,hg,hs⟩ := h
  refine ⟨T,ht,?_,fun s ↦ chosen k hd (hg s) e,sum k hs e⟩
  intro s t he
  simp only [part,hf s t he]

/-- Only the selected event needs an idle bit at every carry. On the
uniform experiment the probability of selecting nothing must be small. -/
def Selector (D : offer) (d b j : ℕ) (η : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (T : I → set) (F : I → Bad),
    Fintype.card I ≤ j ∧ Unique k F ∧ (∀ i, Valid k (T i) (F i) D d b) ∧
      mean k (nullLaw) (missing k F) ≤ η

theorem certificate {D : offer} {a d b j : ℕ} {η : ℝ} (hd : Mixture wire D a)
    (h : Selector k D d b j η) : Certificate k D d (a+b+1) j η := by
  obtain ⟨I,hI,T,F,hi,hu,ht,hm⟩ := h
  refine ⟨I,hI,fun i ↦ part k D (F i) true,fun i ↦ part k D (F i) false,hi,
    fun i ↦ eligible_part k hd (ht i) _,fun i ↦ eligible_part k hd (ht i) _,both k D hu,?_⟩
  rw [remainder k D hu]
  exact hm

end

section

theorem security (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i) (hl : Hard dims)
    (P B J : Polynomial ℕ) {η : ℕ → ℝ} (hη : negligible (fun i ↦ ENNReal.ofReal (η i)))
    (D : ∀ i, ViewObserver i) (hD : Small D P)
    (hc : ∀ᶠ i in atTop, Selector i (D i) (dims (atRoot i)) (B.eval i) (J.eval i) (η i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply BlockCertificates.security dims hd hl P (P+B+1) J hη D hD
  filter_upwards [hc] with i hi
  rw [Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_one]
  exact certificate i (hD i) hi

end

end FormalProof4FHE.LWE.GSWOneCircular.BlockSelection
