import FormalProof4FHE.LWE.GSWOneCircularHiddenEntriesCorrection

/-! # Per-column unread mask entries and fresh GSW security -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.HiddenEntries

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

/-! ## Counting uniform secrets missed by a list of entries -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Cols" => Fin (count k)
local notation "View" => StoredParity.Circuit.View k

local notation "set" => Finset (Fin (dimension k))

local notation "Missing" => StoredParity.Circuit.View k → Fin (count k) → Finset (Fin (dimension k))

local notation "Bad" => Bits (dimension k) → StoredParity.Circuit.View k → Bool

/-- Fixed positions of a uniform key are simultaneously zero with the expected probability. -/
theorem absent {n h : ℕ} (V : Finset (Fin n)) (p : Bits n → Bool)
    (hp : ∀ s, p s → h ≤ V.card ∧ ∀ i ∈ V, s i ≠ true) :
    (𝔼 s, if p s then (1:ℝ) else 0) ≤ (1/2:ℝ)^h := by
  rw [Fintype.expect_eq_sum_div_card,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul,mul_one,div_pow,one_pow,div_le_div_iff₀ (by positivity)
      (by positivity),one_mul]
  let S := Finset.univ.filter (fun s ↦ p s = true)
  suffices S.card * 2^h ≤ Fintype.card (Bits n) by exact_mod_cast this
  by_cases hs : S.Nonempty
  · obtain ⟨s,hs⟩ := hs
    have hh := (hp s (Finset.mem_filter.mp hs).2).1
    let f := fun (u : ↥S) (i : ↥(Vᶜ)) ↦ u.val i.val
    have hf : Function.Injective f := by
      intro u v huv
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ V
      · have hu := (hp u.val (Finset.mem_filter.mp u.property).2).2 _ hi
        have hv := (hp v.val (Finset.mem_filter.mp v.property).2).2 _ hi
        simp only [Bool.not_eq_true] at hu hv
        exact hu.trans hv.symm
      exact congrFun huv ⟨i,Finset.mem_compl.mpr hi⟩
    have hc := Fintype.card_le_of_injective f hf
    rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] at hc
    refine (Nat.mul_le_mul hc (Nat.pow_le_pow_right (by decide : 0 < 2) hh)).trans ?_
    rw [← pow_add,Finset.card_compl_add_card,Fintype.card_fin]
    simp [Bits]
  simp [Finset.not_nonempty_iff_eq_empty.mp hs]

/-- Each test is allowed to see only the secret outside A. -/
noncomputable def miss (T A : set) (L : Missing) (h : ℕ) (c : Cols) : Bad :=
  fun s v ↦ if Needed k T c then
    decide (h ≤ (L v c \ A).card) && !decide (1 ≤ ((L v c \ A).filter (fun i ↦ s i = true)).card)
    else false

theorem missed (T A : set) (L : Missing) (h : ℕ) (c : Cols) (s : Ks) (v : View) :
    miss k T A L h c s v = true ↔ Needed k T c ∧ h ≤ (L v c \ A).card ∧
      ∀ i ∈ L v c \ A, s i ≠ true := by
  simp [miss,Finset.one_le_card,Finset.Nonempty]

theorem unlikely (T A : set) (L : Missing) (h : ℕ) (c : Cols) :
    chance k (miss k T A L h c) ≤ (1/2:ℝ)^h := by
  apply OmissionTests.bounded
  intro x
  exact absent (L x c \ A) (fun s ↦ miss k T A L h c s x) (fun s hs ↦ ((missed k T A L h c s x).mp hs).2)

end

/-! ## Reading the missing entry reports with a pair of counters -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "wire" => StoredParity.Circuit.wires k
local notation "Cols" => Fin (count k)
local notation "Pos" => Fin (dimension k)
local notation "View" => StoredParity.Circuit.View k

local notation "set" => Finset (Fin (dimension k))

local notation "Missing" => StoredParity.Circuit.View k → Fin (count k) → Finset (Fin (dimension k))

def Flags (L : Missing) (b : ℕ) :=
  ∀ c i, Builds wire {fun x ↦ decide (i ∈ L x c)} b

def cost (b : ℕ) := counter N b + counter N b + 1

theorem outside (T A : set) (L : Missing) (h : ℕ) (c : Cols) :
    OmissionTests.Public k A (miss k T A L h c) := by
  intro s t ht
  funext v
  have he : (L v c \ A).filter (fun i ↦ t i = true) =
      (L v c \ A).filter (fun i ↦ s i = true) := by
    ext i
    by_cases hi : i ∈ A
    · simp [hi]
    simp [ht i hi]
  unfold miss
  rw [he]

theorem gate {L : Missing} {b : ℕ} (hl : Flags k L b)
    (c : Cols) (A : set) (s : Ks) (h : ℕ) (T : set) :
    Builds wire {miss k T A L h c s} (cost k b) := by
  have hu (i : Pos) : Builds wire {fun v ↦ decide (i ∈ L v c \ A)} b := by
    by_cases hi : i ∈ A
    · convert (Builds.constant wire false).budget (Nat.zero_le b) using 1
      congr 1
      funext x
      simp [hi]
    convert hl c i using 1
    congr 1
    funext x
    simp [hi]
  let H (v : View) := (L v c \ A).filter fun i ↦ s i = true
  have hh (i : Pos) : Builds wire {fun v ↦ decide (i ∈ H v)} b := by
    by_cases hi : s i = true
    · convert hu i using 1
      congr 1
      funext x
      simp [H,hi]
    convert (Builds.constant wire false).budget (Nat.zero_le b) using 1
    congr 1
    funext x
    simp [H,hi]
  unfold miss
  by_cases he : Needed k T c
  · simp only [ite_eq_left he]
    exact combine (NativeAdaptive.count_gate (fun v ↦ L v c \ A) hu h) (NativeAdaptive.count_gate H hh 1)
      (fun a b ↦ a && !b)
  simp only [ite_eq_right he]
  exact (Builds.constant wire false).budget (Nat.zero_le _)

end

/-! ## Two ways to withhold coordinates when checking one column -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Cols" => Fin (count k)
local notation "View" => StoredParity.Circuit.View k

local notation "set" => Finset (Fin (dimension k))

local notation "Missing" => StoredParity.Circuit.View k → Fin (count k) → Finset (Fin (dimension k))

theorem reserves {n d : ℕ} (T : Finset (Fin n)) (ht : 2*d ≤ T.card) :
    ∃ A : Bool → Finset (Fin n), (∀ j, A j ⊆ T ∧ d ≤ (A j).card) ∧
      Disjoint (A false) (A true) := by
  obtain ⟨V,_,hv,he⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset T)
    (show (∅ : Finset (Fin n)).card ≤ d by simp) (by omega)
  refine ⟨fun j ↦ if j then T \ V else V,?_,Finset.disjoint_sdiff⟩
  intro j
  cases j
  · exact ⟨hv,he.ge⟩
  refine ⟨Finset.sdiff_subset,?_⟩
  simp only [ite_true,Finset.card_sdiff_of_subset hv]
  omega

theorem many {n h : ℕ} (A : Bool → Finset (Fin n)) (ha : Disjoint (A false) (A true))
    (U : Finset (Fin n)) (hu : 2*h ≤ U.card) :
    ∃ j, h ≤ (U \ A j).card := by
  have hs : U ⊆ (U \ A false) ∪ (U \ A true) := by
    intro i hi
    by_cases hi' : i ∈ A false
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi,Finset.disjoint_left.mp ha hi'⟩)
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,hi'⟩)
  have hh := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  by_cases he : h ≤ (U \ A false).card
  · exact ⟨false,he⟩
  exact ⟨true,by omega⟩

def EnoughEntries (T : set) (L : Missing) (h : ℕ) :=
  ∀ v c, Needed k T c → 2*h ≤ (L v c).card

noncomputable def tests (T : set) (A : Bool → set) (L : Missing) (h : ℕ)
    (j : Bool × Cols) := miss k T (A j.1) L h j.2

theorem cover {T : set} {A : Bool → set} {L : Missing} {h : ℕ}
    (ha : Disjoint (A false) (A true)) (hh : EnoughEntries k T L h) (s : Ks) (v : View)
    (hf : ¬ OmissionTests.any k (tests k T A L h) s v) : Covered k T s (L v) := by
  intro c hc
  obtain ⟨j,hj⟩ := many A ha _ (hh v c hc)
  by_contra he
  refine hf ⟨(j,c),(missed k _ _ _ _ _ s v).mpr ⟨hc,hj,?_⟩⟩
  intro i hi hi'
  exact he ⟨i,(Finset.mem_sdiff.mp hi).1,hi'⟩

end

/-! ## Paying for two checks per stored column -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "Cols" => Fin (count k)
local notation "View" => StoredParity.Circuit.View k

local notation "set" => Finset (Fin (dimension k))

local notation "Missing" => StoredParity.Circuit.View k → Fin (count k) → Finset (Fin (dimension k))

/-- A report may select its unread rows after seeing the input. The rows
may differ from column to column. -/
def Partial (D : offer) (d b h : ℕ) :=
  ∃ (T : set) (L : Missing), 2*d ≤ T.card ∧ Flags k L b ∧
    Unused k T L D ∧ EnoughEntries k T L h

theorem criterion {D : offer} {d b h : ℕ} (hx : Partial k D d b h) :
    Criterion k D d (cost k b) (2 * count k) ((1/2:ℝ)^h) := by
  obtain ⟨T,L,ht,hl,hu,hh⟩ := hx
  obtain ⟨A,ha,hd⟩ := reserves T ht
  obtain ⟨B,hB⟩ := stable k _ _ _ hu _ (cover k hd hh)
  refine ⟨T,by omega,Bool × Cols,inferInstance,tests k T A L h,B,?_,?_,?_,hB⟩
  · rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  · intro j
    exact ⟨A j.1,(ha _).1,(ha _).2,outside k _ _ _ _ _,fun s ↦ gate k hl _ _ s _ _⟩
  intro j
  exact unlikely k T (A j.1) L h j.2

end

section

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (adder)

noncomputable def budget (B : Polynomial ℕ) : Polynomial ℕ :=
  let z₀ := size * (size*(B+1)+size*(4*size+2)) + size
  z₀ + z₀ + 1

theorem budget_eval (i : ℕ) (B : Polynomial ℕ) : (budget B).eval i = cost i (B.eval i) := by
  simp only [budget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,
    Polynomial.eval_one,size_eq,cost,counter,adder,add_zero]

theorem security (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i) (hl : Hard dims)
    (P B : Polynomial ℕ) (u : ℕ → ℕ) (hu : negligible (fun i ↦ ENNReal.ofReal ((1/2:ℝ)^(u i))))
    (D : ∀ i, ViewObserver i) (hD : Small D P)
    (hc : ∀ᶠ i in atTop, Partial i (D i) (dims (atRoot i)) (B.eval i) (u i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply OmissionTests.security dims hd hl P (budget B) (2 * rowPolynomial)
    (Eventually.of_forall fun i ↦ by positivity) hu D hD
  filter_upwards [hc] with i hi
  rw [budget_eval,Polynomial.eval_mul,Polynomial.eval_ofNat,rowPolynomial_eval]
  exact criterion i hi

/-- It suffices to omit twice the square of the bit length per relevant column. -/
theorem sparse (hl : Hard twoWidths) (P B : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hD : Small D P)
    (hc : ∀ᶠ i in atTop, Partial i (D i) (twoWidths (atRoot i)) (B.eval i) (IntervalBits.band i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) :=
  security twoWidths twoWidths_fits hl P B _ IntervalBits.decay D hD hc

end

end FormalProof4FHE.LWE.GSWOneCircular.HiddenEntries
