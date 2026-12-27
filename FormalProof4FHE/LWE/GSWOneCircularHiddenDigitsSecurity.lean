import FormalProof4FHE.LWE.GSWOneCircularHiddenDigitsBounds

/-! # Changing the unused rows at every mask bit in the original game -/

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

/-! ## Records that may depend on the secret and the entire input -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Pub" => publicSamples k
local notation "obs" => HelperEntropy.Observation k
local notation "View" => StoredParity.Circuit.View k
local notation "save" => storeTranscript (native k) (n := N) (p := Pub)

local notation "set" => Finset (Fin (dimension k))

local notation "Fun" => HelperEntropy.Observation k → ℝ

variable {J : Type} [Fintype J]

/-- If one endpoint of an unread flip has this record, the other endpoint
has the same record and the same acceptance probability. -/
def Safe (T : set) (s : Ks) (D : offer) (f : obs → J) (j : J) :=
  ∀ c t, Affected k T c t → ∃ r, IntervalBits.Active k s r ∧
    ∀ X, digit k X r c t.val = false →
      let X' := X + bump k r c t.val
      f X = j ∨ f X' = j → f X' = f X ∧ test k D X' = test k D X

noncomputable def bound (T : set) (s : Ks) (D : offer) (f : obs → J) (a : ℝ) (X : obs) :=
  if Safe k T s D f (f X) then test k D X else a

theorem bounded (T : set) (s : Ks) (D : offer) (f : obs → J) (a : ℝ) :
    Sum k T s (bound k T s D f a) := by
  let g (j : J) (X : obs) :=
    if f X = j ∧ Safe k T s D f j then test k D X - a else 0
  let G : Option J → Fun := fun i ↦ match i with
    | none => fun _ ↦ a
    | some j => g j
  refine ⟨Option J,inferInstance,G,?_,?_⟩
  · rintro (_|j) c t hc
    · exact ⟨none,trivial,fun _ _ ↦ rfl⟩
    by_cases hj : Safe k T s D f j
    · obtain ⟨r,hr,he⟩ := hj c t hc
      refine ⟨r,hr,?_⟩
      intro X hx
      change g j (X + bump k r c t.val) = g j X
      by_cases hm : f X = j ∨ f (X + bump k r c t.val) = j
      · obtain ⟨hf,ht⟩ := he X hx hm
        simp only [g,hf,ht]
      simp [g,(not_or.mp hm).1,(not_or.mp hm).2]
    refine ⟨none,trivial,?_⟩
    intro X _
    change g j (X + bump k none c t.val) = g j X
    simp [g,hj]
  intro X
  rw [Fintype.sum_option]
  change _ = a + ∑ j, g j X
  rw [Finset.sum_eq_single (f X)]
  · unfold bound g
    split <;> simp_all only [and_self,ite_true,and_false,ite_false,add_zero]
    abel
  · intro j _ hj
    simp [g,Ne.symm hj]
  simp

theorem sandwich (T : set) (s : Ks) (D : offer) (f : obs → J)
    (p : View → Prop) (h : ∀ X, ¬p (save X) → Safe k T s D f (f X)) :
    Bounds k T s D p := by
  refine ⟨_,_,bounded k T s D f 0,bounded k T s D f 1,?_⟩
  intro X
  have hx := unit k D X
  by_cases he : Safe k T s D f (f X)
  · simpa [bound,he] using (unit k (flag k p) X).1
  have hp := not_not.mp (mt (h X) he)
  simp [bound,he,test,flag,hp] at hx ⊢
  exact hx

end

/-! ## Adapting the unused rows separately at every bit -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Pub" => publicSamples k
local notation "Cols" => Fin (count k)
local notation "Pos" => Fin (dimension k)
local notation "Dig" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "obs" => HelperEntropy.Observation k
local notation "View" => StoredParity.Circuit.View k
local notation "save" => storeTranscript (native k) (n := N) (p := Pub)

local notation "set" => Finset (Fin (dimension k))

local notation "Hidden" => Fin (TFHE.Gadget.Base.Parameters.levels (native k)) →
  Fin (count k) → Finset (Fin (dimension k))
local notation "Report" => Fin (TFHE.Gadget.Base.Parameters.levels (native k)) →
  StoredParity.Circuit.View k → Fin (count k) → Finset (Fin (dimension k))

def recordAt (L : Report) (X : obs) : Hidden := fun t ↦ L t (save X)

/-- Flipping one reported bit leaves the record and the decision unchanged.
The report is checked at both possible values of that bit. -/
def Unread (T : set) (L : Report) (D : offer) :=
  ∀ c t, Affected k T c t → ∀ (i : Pos) (X : obs), digit k X (some i) c t.val = false →
    let X' := X + bump k (some i) c t.val
    i ∈ L t (save X) c ∨ i ∈ L t (save X') c →
      recordAt k L X' = recordAt k L X ∧ test k D X' = test k D X

def Many (T : set) (L : Report) (h : ℕ) :=
  ∀ v c t, Affected k T c t → 2*h ≤ (L t v c).card

theorem safe {T : set} {L : Report} {D : offer} (hu : Unread k T L D)
    (s : Ks) (X : obs)
    (hs : ∀ c t, Affected k T c t → ∃ i ∈ L t (save X) c, s i = true) :
    Safe k T s D (recordAt k L) (recordAt k L X) := by
  intro c t ht
  obtain ⟨i,hi,he⟩ := hs c t ht
  refine ⟨some i,he,?_⟩
  intro X₀ hx X₁ hm
  apply hu _ _ ht i X₀ hx
  change i ∈ recordAt k L X₀ t c ∨ i ∈ recordAt k L X₁ t c
  rcases hm with h|h
  · rw [h]
    exact Or.inl hi
  rw [h]
  exact Or.inr hi

/-- A global form of the unread condition, convenient for adaptive observations. -/
def Reads (T : set) (L : Report) (D : offer) :=
  ∀ X X' : obs, X'.2 = X.2 →
    (∀ i c (t : Dig), ¬ (i ∈ L t (save X) c ∧ Affected k T c t) →
      digit k X' (some i) c t.val = digit k X (some i) c t.val) →
      recordAt k L X' = recordAt k L X ∧ test k D X' = test k D X

theorem unread {T : set} {L : Report} {D : offer} (h : Reads k T L D) : Unread k T L D := by
  intro c t ht i X hx X' hm
  have he : X'.2 = X.2 := by simp [X',bump]
  have hh (j : Pos) (a : Cols) (b : Dig) (hn : ¬ (j = i ∧ a = c ∧ b = t)) :
      digit k X' (some j) a b.val = digit k X (some j) a b.val := by
    apply IntervalBits.elsewhere k X _ _ _ _ t.isLt b.isLt hx
    exact fun e ↦ hn ⟨Option.some.inj e.1,e.2.1,Fin.ext e.2.2⟩
  rcases hm with hm|hm
  · apply h _ _ he
    intro j a b he'
    apply hh
    rintro ⟨rfl,rfl,rfl⟩
    exact he' ⟨hm,ht⟩
  have hr := h _ _ he.symm (fun j a b he' ↦ (hh j a b (by
    rintro ⟨rfl,rfl,rfl⟩
    exact he' ⟨hm,ht⟩)).symm)
  exact ⟨hr.1.symm,hr.2.symm⟩

end

/-! ## Fresh GSW security with separately reported mask bits -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "Cols" => Fin (count k)
local notation "Dig" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "View" => StoredParity.Circuit.View k

local notation "set" => Finset (Fin (dimension k))

local notation "W" => width k

local notation "Report" => Fin (TFHE.Gadget.Base.Parameters.levels (native k)) →
  StoredParity.Circuit.View k → Fin (count k) → Finset (Fin (dimension k))

/-- All responses are free. Only the indicated bits of the masks must
remain unread. The sets of unread rows need have no common member. -/
def Access (D : offer) (d b h : ℕ) :=
  ∃ (T : set) (L : Report), 2*d ≤ T.card ∧ (∀ t, Flags k (L t) b) ∧
    Unread k T L D ∧ Many k T L h

theorem supported {D : offer} {d b h : ℕ} (hx : Access k D d b h) :
    Supported k D d (cost k b) (W * (2 * count k)) ((1/2:ℝ)^h) := by
  obtain ⟨T,L,ht,hl,hu,hh⟩ := hx
  obtain ⟨A,ha,hd⟩ := HiddenEntries.reserves T ht
  let F (j : Dig × Bool × Cols) := miss k T (A j.2.1) (L j.1) h j.2.2
  refine ⟨T,by omega,Dig × Bool × Cols,inferInstance,F,?_,?_,?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Fintype.card_fin]
    exact le_rfl
  · intro j
    exact ⟨A j.2.1,(ha _).1,(ha _).2,HiddenEntries.outside k _ _ _ _ _,
      fun s ↦ HiddenEntries.gate k (hl _) _ _ s _ _⟩
  · intro j
    exact HiddenEntries.unlikely k T _ _ _ _
  intro s
  apply sandwich k _ _ _ (recordAt k L)
  intro X hx
  apply safe k hu
  intro c t he
  obtain ⟨j,hj⟩ := HiddenEntries.many A hd _ (hh _ _ _ he)
  obtain ⟨u,v,e,hi,hv,hne,hb,hc,_⟩ := he
  by_contra hm
  refine hx ⟨(t,j,c),(HiddenEntries.missed k _ _ _ _ _ _ _).mpr
    ⟨⟨u,v,e,hi,hv,hne,hb,hc⟩,hj,?_⟩⟩
  intro i h' hi'
  exact hm ⟨i,(Finset.mem_sdiff.mp h').1,hi'⟩

end

section

theorem security (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i) (hl : Hard dims)
    (P B : Polynomial ℕ) (u : ℕ → ℕ) (hu : negligible (fun i ↦ ENNReal.ofReal ((1/2:ℝ)^(u i))))
    (D : ∀ i, ViewObserver i) (hD : Small D P)
    (hc : ∀ᶠ i in atTop, Access i (D i) (dims (atRoot i)) (B.eval i) (u i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply family dims hd hl P (HiddenEntries.budget B) ((Polynomial.X+1)^2 * (2*rowPolynomial))
    (Eventually.of_forall fun i ↦ by positivity) hu D hD
  filter_upwards [hc] with i hi
  rw [HiddenEntries.budget_eval,Polynomial.eval_mul,Polynomial.eval_mul,
    Polynomial.eval_ofNat,rowPolynomial_eval,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_one]
  exact supported i hi

theorem sparse (hl : Hard twoWidths) (P B : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hD : Small D P)
    (hc : ∀ᶠ i in atTop, Access i (D i) (twoWidths (atRoot i)) (B.eval i) (IntervalBits.band i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) :=
  security twoWidths twoWidths_fits hl P B _ IntervalBits.decay D hD hc

end

end FormalProof4FHE.LWE.GSWOneCircular.HiddenDigits
