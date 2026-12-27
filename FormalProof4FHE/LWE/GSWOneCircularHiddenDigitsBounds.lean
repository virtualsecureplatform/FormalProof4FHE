import FormalProof4FHE.LWE.GSWOneCircularHiddenEntriesSecurity

/-! # Sums insensitive to selected mask or response bits -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.HiddenDigits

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

/-! ## A separate idle row for each affected bit of a column -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Pub" => publicSamples k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Cols" => Fin (count k)

local notation "set" => Finset (Fin (dimension k))

local notation "W" => width k

local notation "row" => publicColumn (native k) (n := N) (p := Pub)

local notation "Fun" => HelperEntropy.Observation k → ℝ

/-- A different row can absorb each possible carry. -/
def Supports (T : set) (s : Ks) (F : Fun) :=
  ∀ c t, Affected k T c t →
    ∃ r, IntervalBits.Active k s r ∧ Idle k F r c t.val

theorem column {T : set} {s : Ks} {F : Fun} (hf : Supports k T s F)
    (v : Y) (c : Cols) :
    mass k F s (v + Pi.single c (upperPart k T s c)) = mass k F s v := by
  by_cases hz : upperPart k T s c = 0
  · simp [hz]
  obtain ⟨i,j,b,hi,hj,hij,hl,he,hb⟩ := HiddenEntries.change k T s c hz
  rw [hb,Pi.single_neg,← sub_eq_add_neg]
  apply negative k s c (show b.val ≤ W from b.isLt.le) F _ v
  intro t ht hw
  exact hf c ⟨t,hw⟩ ⟨i,j,b,hi,hj,hij,hl,he,ht⟩

theorem all_columns {T : set} {s : Ks} {F : Fun} (hf : Supports k T s F)
    (v : Y) (U : Finset Cols) :
    mass k F s (v + ∑ c ∈ U, Pi.single c (upperPart k T s c)) = mass k F s v := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert c U hc ih =>
    rw [Finset.sum_insert hc,add_comm (Pi.single _ _),← add_assoc,column k hf,ih]

theorem cancel {T : set} {s : Ks} {F : Fun} (hf : Supports k T s F) (v : Y) :
    mass k F s (v + upperPart k T s) = mass k F s v := by
  have he : (∑ c, Pi.single c (upperPart k T s c)) = upperPart k T s := by
    funext c
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← he,all_columns k hf]

/-- The representation may depend on the key and is purely mathematical. -/
def Sum (T : set) (s : Ks) (F : Fun) :=
  ∃ (J : Type) (_ : Fintype J) (f : J → Fun), (∀ j, Supports k T s (f j)) ∧
    ∀ X, F X = ∑ j, f j X

theorem sum_cancel {T : set} {s : Ks} {F : Fun} (hf : Sum k T s F) (v : Y) :
    mass k F s (v + upperPart k T s) = mass k F s v := by
  obtain ⟨J,_,f,h,he⟩ := hf
  unfold mass
  simp only [he,Finset.expect_sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ cancel k (h j) _

end

/-! ## Upper and lower sums of tests insensitive to the omitted terms -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Q" => ZMod (modulus k)
local notation "adj" => observeBody k
local notation "View" => StoredParity.Circuit.View k

local notation "set" => Finset (Fin (dimension k))

local notation "Fun" => HelperEntropy.Observation k → ℝ

/-- Two bounds, with a discrepancy paid on the initial experiment alone. -/
def Bounds (T : set) (s : Ks) (D : offer) (p : View → Prop) :=
  ∃ P Q' : Fun, Sum k T s P ∧ Sum k T s Q' ∧
    ∀ X, P X ≤ test k D X ∧ test k D X ≤ Q' X ∧ Q' X - P X ≤ test k (flag k p) X

theorem fixed {T : set} {s : Ks} {D : offer} {p : View → Prop} (hb : Bounds k T s D p) (v : Y) :
    |rate k D s (v + upperPart k T s) - rate k D s v| ≤ rate k (flag k p) s v := by
  obtain ⟨P,Q',hp,hq,h⟩ := hb
  have up (u : Y) : rate k D s u ≤ mass k Q' s u :=
    Finset.expect_le_expect fun A _ ↦ (h _).2.1
  have low (u : Y) : mass k P s u ≤ rate k D s u :=
    Finset.expect_le_expect fun A _ ↦ (h _).1
  have he : mass k Q' s v - mass k P s v ≤ rate k (flag k p) s v := by
    unfold mass
    rw [← Finset.expect_sub_distrib]
    exact Finset.expect_le_expect fun A _ ↦ (h _).2.2
  have hu := up (v + upperPart k T s)
  have hl := low (v + upperPart k T s)
  rw [sum_cancel k hq] at hu
  rw [sum_cancel k hp] at hl
  exact (abs_sub_le_iff.mpr ⟨sub_le_sub hu (low v),sub_le_sub (up v) hl⟩).trans he

theorem transport {T : set} {s : Ks} {D : offer} {p : View → Prop}
    (hb : Bounds k T s D p) (v : Y) :
    |adj D s (v + upperPart k T s) - adj D s v| ≤ adj (flag k p) s v := by
  rw [AdaptiveOmission.average,AdaptiveOmission.average,AdaptiveOmission.average]
  unfold expectation
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  rw [abs_mul,abs_of_nonneg ENNReal.toReal_nonneg,add_right_comm v (upperPart k T s) x]
  exact mul_le_mul_of_nonneg_left (fixed k hb _) ENNReal.toReal_nonneg

end

/-! ## A security bound for two sums and separately checked exceptions -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "adj" => observeBody k
local notation "View" => StoredParity.Circuit.View k

local notation "set" => Finset (Fin (dimension k))

local notation "Bad" => Bits (dimension k) → StoredParity.Circuit.View k → Bool
local notation "PriceAt" P:arg d:arg ε:arg =>
  Price k (fresh k) d (Polynomial.eval k (queryPoly P)) 1 ε

open OmissionTests (charge any tested baseline)

/-- Only the tests for exceptions and the observer need efficient circuits.
The sums bounding the decision can have arbitrarily many terms. -/
def Supported (D : offer) (d b m₀ : ℕ) (η : ℝ) :=
  ∃ T : set, d ≤ T.card ∧ ∃ (I : Type) (_ : Fintype I) (F : I → Bad),
    Fintype.card I ≤ m₀ ∧ (∀ i, eligible k T d b (F i)) ∧
    (∀ i, chance k (F i) ≤ η) ∧ ∀ s, Bounds k T s D (any k F s)

theorem finite (P : Polynomial ℕ) {d b m₀ : ℕ} {δ η : ℝ}
    (hp : PriceAt P d δ) (hδ : 0 ≤ δ) (hn : 0 ≤ η) {D : offer}
    (hd : Mixture wire D (P.eval k)) (hc : Supported k D d b m₀ η) (hb : b ≤ P.eval k) :
    ReadFilter.gap k D ≤ charge k m₀ δ η := by
  obtain ⟨T,ht,I,hI,F,hi,hf,hη,hs⟩ := hc
  have hf' (i) : eligible k T d (P.eval k) (F i) := by
    obtain ⟨A,ha,ha',he,hg⟩ := hf i
    exact ⟨A,ha,ha',he,fun s ↦ (hg s).budget hb⟩
  have hx := (tested k P hp hδ hf' hη).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr hi) (add_nonneg hδ hn))
  refine le_trans ?_ (add_le_add (add_le_add le_rfl hx) (baseline k P hp hδ ht hd))
  rw [← Finset.expect_const Finset.univ_nonempty (penalty k) (ι := Ks),
    ← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  refine (abs_sub_le _ (adj D s (body k T s)) _).trans (add_le_add ?_ le_rfl)
  exact (abs_sub_le _ (adj D s (body k T s + upperPart k T s)) _).trans
    (add_le_add (erase_lower k D T s) (transport k (hs s) _))

end

section

theorem family (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i) (hl : Hard dims)
    (P B M : Polynomial ℕ) {η : ℕ → ℝ}
    (hn : ∀ᶠ i in atTop, 0 ≤ η i) (hη : negligible (fun i ↦ ENNReal.ofReal (η i)))
    (D : ∀ i, ViewObserver i) (hD : Small D P)
    (hc : ∀ᶠ i in atTop, Supported i (D i) (dims (atRoot i)) (B.eval i) (M.eval i) (η i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  obtain ⟨δ,hδ,hp⟩ := NativeScale.pricing dims hd hl (queryPoly (P+B)) 1
  refine negligible_of_eventuallyLE ?_ (OmissionTests.decay M hδ hη)
  filter_upwards [hn,hp,hc] with i hi hp' hi'
  rw [Polynomial.eval_one] at hp'
  refine ENNReal.ofReal_le_ofReal ((ReadFilter.advantage_le i (D i)).trans
    (finite i (P+B) hp'.2 hp'.1 hi (ReadGates.increase i (hD i) ?_) hi' ?_)) <;>
    rw [Polynomial.eval_add] <;> omega

end

end FormalProof4FHE.LWE.GSWOneCircular.HiddenDigits
