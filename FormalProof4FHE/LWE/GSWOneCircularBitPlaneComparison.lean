import FormalProof4FHE.LWE.GSWOneCircularBitPlaneAverage

/-! # Fresh key comparison with an energy bound on high mask bits -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.BitPlane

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

open DigitSlice (draw addAt maskAt slice coefficient)
open NativeDiagonal (energy energy_rank energy_mean)
open IntervalBits (bitAt bit_add toggle other frame mass)

/-! ## Only high bits internal to the chosen block incur a cost -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Cols" => Fin (count k)

local notation "set" => Finset (Fin (dimension k))

local notation "W" => width k

local notation "Fun" => HelperEntropy.Observation k → ℝ

local notation "Charges" => Fin (count k) → ℕ → Bits (dimension k) → ℝ
local notation "pay" => DigitSlice.bill k

open HiddenEntries (Affected)

def Required (T : set) (F : Fun) (h : ℕ) :=
  ∀ c t, Affected k T c t → ∃ b, b + 2*h ≤ N ∧ Flat k F c t.val ((2:ℝ)^b)

def Covers (T : set) (F : Fun) (b : Charges) :=
  ∀ c l, ∀ s, 0 ≤ b c l s ∧
    ∀ hl : l < W, Affected k T c ⟨l,hl⟩ → ∀ v, |coefficient k F s c l v| ≤ b c l s

theorem cell {T : set} {F : Fun} {h : ℕ} (hr : Required k T F h) (c : Cols) (l : ℕ) :
    ∃ a : Ks → ℝ, (𝔼 s, a s) ≤ (1/2:ℝ)^h ∧ ∀ s, 0 ≤ a s ∧
      ∀ hl : l < W, Affected k T c ⟨l,hl⟩ → ∀ v, |coefficient k F s c l v| ≤ a s := by
  by_cases hu : ∃ hl : l < W, Affected k T c ⟨l,hl⟩
  · obtain ⟨hl,ht⟩ := hu
    obtain ⟨b,hb,hf⟩ := hr _ _ ht
    obtain ⟨a,ha,he⟩ := envelope k F c hl hb hf
    exact ⟨a,ha,fun s ↦ ⟨(he s).1,fun _ _ ↦ (he s).2⟩⟩
  exact ⟨fun _ ↦ 0,by simp,fun _ ↦
    ⟨le_rfl,fun hl ht ↦ (hu ⟨hl,ht⟩).elim⟩⟩

noncomputable def charge (h : ℕ) := (count k:ℝ) * (2 * ((W:ℝ)*(1/2:ℝ)^h))

theorem collect {T : set} {F : Fun} {h : ℕ} (hr : Required k T F h) :
    ∃ b, Covers k T F b ∧ (𝔼 s, ∑ c, pay b s c) ≤ charge k h := by
  choose b hb ht using cell k hr
  refine ⟨b,ht,?_⟩
  rw [Finset.expect_sum_comm]
  have he (c : Cols) : (𝔼 s, pay b s c) ≤ 2 * ((W:ℝ)*(1/2:ℝ)^h) := by
    unfold DigitSlice.bill
    rw [← Finset.mul_expect,Finset.expect_sum_comm]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.range W) (fun l _ ↦ hb c l)
  simpa only [charge,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun c _ ↦ he c)

end

/-! ## Combined cost across all high off-diagonal columns -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Cols" => Fin (count k)
local notation "adj" => observeBody k

local notation "set" => Finset (Fin (dimension k))

local notation "W" => width k

local notation "Fun" => HelperEntropy.Observation k → ℝ

local notation "Charges" => Fin (count k) → ℕ → Bits (dimension k) → ℝ
local notation "high" => NativeHints.upperPart k
local notation "pay" => DigitSlice.bill k

theorem one {T : set} {F : Fun} {b : Charges} (hb : Covers k T F b)
    (s : Ks) (v : Y) (c : Cols) :
    |mass k F s (v + Pi.single c (high T s c)) - mass k F s v| ≤ pay b s c := by
  by_cases hz : high T s c = 0
  · have hp : 0 ≤ pay b s c := mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun l _ ↦ (hb c l s).1)
    simpa [hz] using hp
  obtain ⟨i,j,d,hi,hj,hne,hl,he,hd⟩ := HiddenEntries.change k T s c hz
  rw [hd,← mul_neg_one]
  refine (DigitSlice.column k F s v c (-1) (d.isLt.le : d.val ≤ W)
    (fun l ↦ b c l s) ?_).trans ?_
  · intro l hm
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hm
    exact (hb c l s).2 h₂ ⟨i,j,d,hi,hj,hne,hl,he,h₁⟩
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hh ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hh).2)
    (fun l _ _ ↦ (hb c l s).1)

theorem all_columns {T : set} {F : Fun} {b : Charges} (hb : Covers k T F b)
    (s : Ks) (v : Y) (C : Finset Cols) :
    |mass k F s (v + ∑ c ∈ C, Pi.single c (high T s c)) - mass k F s v| ≤
      ∑ c ∈ C, pay b s c := by
  induction C using Finset.induction_on with
  | empty => simp
  | @insert a C ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha,add_comm (Pi.single _ _),← add_assoc]
    exact (abs_sub_le _ _ _).trans (add_le_add (one k hb s _ a) ih)

theorem batch {T : set} {F : Fun} {b : Charges} (hb : Covers k T F b) (s : Ks) (v : Y) :
    |mass k F s (v + high T s) - mass k F s v| ≤ ∑ c, pay b s c := by
  have he : (∑ c, Pi.single c (high T s c)) = high T s := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← he]
  exact all_columns k hb s v _

theorem mean {T : set} {D : offer} {b : Charges} (hb : Covers k T (test k D) b)
    (s : Ks) (v : Y) :
    |adj D s (v + high T s) - adj D s v| ≤ ∑ c, pay b s c := by
  rw [AdaptiveOmission.average,AdaptiveOmission.average]
  apply DigitSlice.expect_bound
  intro e
  rw [add_right_comm v (high T s) e]
  exact batch k hb s (v+e)

end

/-! ## A full key comparison from the Walsh energy of actual bit positions -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "adj" => observeBody k

local notation "set" => Finset (Fin (dimension k))

local notation "PriceAt" P:arg d:arg ε:arg =>
  Price k (fresh k) d (Polynomial.eval k (queryPoly P)) 1 ε

local notation "Rows" => Bits (dimension k) → Bits (dimension k) → ℝ

local notation "high" => NativeHints.upperPart k

theorem finite (P : Polynomial ℕ) {d h : ℕ} {δ : ℝ} (hp : PriceAt P d δ)
    (hδ : 0 ≤ δ) {D : offer} (hd : Mixture wire D (P.eval k))
    {T : set} (ht : d ≤ T.card) (hr : Required k T (test k D) h) :
    ReadFilter.gap k D ≤ penalty k + charge k h + (δ + δ) := by
  obtain ⟨b,hb,he⟩ := collect k hr
  refine le_trans ?_ (add_le_add (add_le_add le_rfl he) (OmissionTests.baseline k P hp hδ ht hd))
  rw [← Finset.expect_const Finset.univ_nonempty (penalty k) (ι := Ks),
    ← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  refine (abs_sub_le _ (adj D s (body k T s)) _).trans (add_le_add ?_ le_rfl)
  exact (abs_sub_le _ (adj D s (body k T s + high T s)) _).trans
    (add_le_add (erase_lower k D T s) (mean k hb s _))

end

section

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

theorem decay (u : ℕ → ℕ) (hu : negligible (fun i ↦ ENNReal.ofReal ((1/2:ℝ)^(u i)))) :
    negligible (fun i ↦ ENNReal.ofReal (charge i (u i))) := by
  have h := scaled rowPolynomial (scaled 2 (scaled ((Polynomial.X+1)^2) hu))
  refine negligible_of_le ?_ h
  intro i
  rw [charge,rowPolynomial_eval,Polynomial.eval_ofNat,Polynomial.eval_pow,
    Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,Nat.cast_ofNat]
  exact le_rfl

theorem uniform (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i) (hl : Hard dims)
    (P : Polynomial ℕ) (u : ℕ → ℕ) (hu : negligible (fun i ↦ ENNReal.ofReal ((1/2:ℝ)^(u i)))) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ D : ViewObserver i, Mixture (StoredParity.Circuit.wires i) D (P.eval i) →
        ∀ T : Finset (Fin (dimension i)), dims (atRoot i) ≤ T.card →
          Required i T (test i D) (u i) → ReadFilter.gap i D ≤ ε i := by
  obtain ⟨δ,hδ,hp⟩ := NativeScale.pricing dims hd hl (queryPoly P) 1
  refine ⟨_,negligible_ofReal_add (negligible_ofReal_add NativeHints.penalty_small
    (decay u hu)) (negligible_ofReal_add hδ hδ),?_⟩
  filter_upwards [hp] with i hp'
  rw [Polynomial.eval_one] at hp'
  exact fun _ hD _ ht hr ↦ finite i P hp'.2 hp'.1 hD ht hr

theorem family (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i) (hl : Hard dims)
    (P : Polynomial ℕ) (u : ℕ → ℕ) (hu : negligible (fun i ↦ ENNReal.ofReal ((1/2:ℝ)^(u i))))
    (D : ∀ i, ViewObserver i) (hD : Small D P)
    (hc : ∀ᶠ i in atTop, ∃ T : Finset (Fin (dimension i)), dims (atRoot i) ≤ T.card ∧
      Required i T (test i (D i)) (u i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  obtain ⟨ε,he,hε⟩ := uniform dims hd hl P u hu
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [hε,hc] with i hi hi'
  obtain ⟨T,ht,hr⟩ := hi'
  exact ENNReal.ofReal_le_ofReal ((ReadFilter.advantage_le i _).trans (hi _ (hD i) _ ht hr))

end

end FormalProof4FHE.LWE.GSWOneCircular.BitPlane
