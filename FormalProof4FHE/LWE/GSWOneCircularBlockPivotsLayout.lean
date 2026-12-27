import FormalProof4FHE.LWE.GSWOneCircularBlockPivotsSecurity

/-! # Disjoint blocks with a fixed set of omitted bits for every circuit degree -/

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

/-! ## Fitting disjoint blocks and their pivots into the native secret -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Pos" => Fin (dimension k)

local notation "set" => Finset (Fin (dimension k))

local notation "Graph" => Pairs (dimension k)

local notation "Blocks" => Fin (dimension k) → Finset (Fin (dimension k))

def Layout (V : set) (T : Blocks) (d h : ℕ) :=
  V.card = h ∧ (∀ i, (T i).card = d) ∧ (∀ i ∈ V, Disjoint V (T i)) ∧
    ∀ i ∈ V, ∀ j ∈ V, i ≠ j → Disjoint (T i) (T j)

theorem layout {h d : ℕ} (hh : 0 < h) (hn : h * (d+1) ≤ N) :
    ∃ (V : set) (T : Blocks), Layout k V T d h := by
  have hc : Fintype.card (Fin h × Option (Fin d)) ≤ Fintype.card Pos := by simpa using hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let p := fun (i : Fin h) ↦ e (i,none)
  let b := fun (i : Fin h) (j : Fin d) ↦ e (i,some j)
  have hp : Function.Injective p := fun _ _ he ↦ congrArg Prod.fst (e.injective he)
  have hb (i : Fin h) : Function.Injective (b i) := fun _ _ he ↦
    Option.some.inj (congrArg Prod.snd (e.injective he))
  let : Nonempty (Fin h) := ⟨⟨0,hh⟩⟩
  let f := Function.invFun p
  have hf (i : Fin h) : f (p i) = i := Function.leftInverse_invFun hp i
  let V := Finset.univ.image p
  let T (i : Pos) := Finset.univ.image (b (f i))
  refine ⟨V,T,?_,?_,?_,?_⟩
  · simp [V,Finset.card_image_of_injective _ hp]
  · intro i
    simp [T,Finset.card_image_of_injective _ (hb _)]
  · intro i _
    apply Finset.disjoint_left.mpr
    intro a ha ha'
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨t,_,he⟩ := Finset.mem_image.mp ha'
    have h : some t = none := congrArg Prod.snd (e.injective he)
    contradiction
  intro i hi j hj he
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hj
  apply Finset.disjoint_left.mpr
  intro a ha ha'
  obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨t,_,he'⟩ := Finset.mem_image.mp ha'
  have h : f (p v) = f (p u) := congrArg Prod.fst (e.injective he')
  rw [hf,hf] at h
  exact he (congrArg p h.symm)

theorem fits : ∀ᶠ i in atTop, ∃ V T,
    Layout i V T (twoWidths (atRoot i)) (IntervalBits.band i) := by
  filter_upwards [IntervalBits.band_small 1,eventually_ge_atTop 9] with i hi hi'
  rw [pow_one] at hi
  apply layout i (by unfold IntervalBits.band; positivity)
  rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
  have he : twoWidths (atRoot i) + 1 ≤ 19*(i+1) := by
    unfold twoWidths
    have := PrecisionGates.at_root i hi'
    omega
  refine (Nat.mul_le_mul (hi.trans (show i ≤ i+1 by omega)) he).trans ?_
  have hx : 19 ≤ 2*(i+1)^3 := by
    have := Nat.pow_le_pow_left (show 10 ≤ i+1 by omega) 3
    omega
  calc
    _ = 19*(i+1)^2 := by ring
    _ ≤ (2*(i+1)^3)*(i+1)^2 := Nat.mul_le_mul_right _ hx
    _ = _ := by ring

end

/-! ## A single designated mask row in any affected column -/

section

variable (k : ℕ)
local notation "Cols" => Fin (count k)
local notation "Pos" => Fin (dimension k)
local notation "Dig" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))

local notation "set" => Finset (Fin (dimension k))

local notation "Blocks" => Fin (dimension k) → Finset (Fin (dimension k))

local notation "Bit" => Fin (dimension k) × Fin (count k) ×
  Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "high" => IntervalBits.top k (2 * (k+1))

noncomputable def omitted (V : set) (T : Blocks) : Finset Bit :=
  Finset.univ.filter fun x ↦ x.1 ∈ V ∧ Affected k (T x.1) x.2.1 x.2.2

theorem mem_omitted (V : set) (T : Blocks) (i : Pos) (c : Cols) (t : Dig) :
    (i,c,t) ∈ omitted k V T ↔ i ∈ V ∧ Affected k (T i) c t := by
  simp [omitted]

theorem unique_row {V : set} {T : Blocks} {d h : ℕ} (hl : Layout k V T d h)
    {i j : Pos} {c : Cols} {a b : Dig}
    (hi : (i,c,a) ∈ omitted k V T) (hj : (j,c,b) ∈ omitted k V T) : i = j := by
  obtain ⟨hi,u,v,l,hu,_,_,_,hc,_⟩ := (mem_omitted k _ _ _ _ _).mp hi
  obtain ⟨hj,x,y,r,hx,_,_,_,hc',_⟩ := (mem_omitted k _ _ _ _ _).mp hj
  have he := congrArg (address k) (hc.symm.trans hc')
  rw [NativeHints.address_pair,NativeHints.address_pair] at he
  have he' : u = x := congrArg Prod.fst (Option.some.inj he)
  by_contra hne
  exact Finset.disjoint_left.mp (hl.2.2.2 _ hi _ hj hne) hu (he'.symm ▸ hx)

theorem size_bound {V : set} {T : Blocks} {d h : ℕ} (hl : Layout k V T d h) :
    (omitted k V T).card ≤ h*(d*(2*(k+1)))^2 := by
  let E (i : Pos) := (T i) ×ˢ ((T i) ×ˢ (high ×ˢ high))
  let B (i : Pos) : Finset Bit := (E i).image fun (u,v,l,t) ↦
    (i,levelRow k (u,v.succ) l,t)
  have hs : omitted k V T ⊆ V.biUnion B := by
    rintro ⟨i,c,t⟩ hx
    obtain ⟨hi,u,v,l,hu,hv,_,hb,rfl,ht⟩ := (mem_omitted k _ _ _ _ _).mp hx
    have hh (z₀ : Dig) (hz : cutoff k ≤ z₀.val) : z₀ ∈ high :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩
    refine Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_image.mpr ⟨(u,v,l,t),?_,rfl⟩⟩
    exact Finset.mem_product.mpr ⟨hu,Finset.mem_product.mpr
      ⟨hv,Finset.mem_product.mpr ⟨hh l hb,hh t (hb.trans ht)⟩⟩⟩
  refine (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans ?_)
  rw [← hl.1,← smul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ ↦ Finset.card_image_le.trans ?_
  simp only [E,Finset.card_product,hl.2.1]
  have he := IntervalBits.top_card k (2*(k+1))
  refine (Nat.mul_le_mul_left d (Nat.mul_le_mul_left d (Nat.mul_le_mul he he))).trans_eq ?_
  ring

end

/-! ## One fixed set of unused bits for all polynomial observers -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "Pos" => Fin (dimension k)
local notation "Dig" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))

local notation "set" => Finset (Fin (dimension k))

local notation "Blocks" => Fin (dimension k) → Finset (Fin (dimension k))

local notation "Bit" => Fin (dimension k) × Fin (count k) ×
  Fin (TFHE.Gadget.Base.Parameters.levels (native k))

abbrev Address := Bit

def Avoids (E : Finset (Address k)) (D : offer) :=
  ∀ i c t, (i,c,t) ∈ E → Idle k (test k D) (some i) c t.val

theorem fixed {V : set} {T : Blocks} {d h : ℕ} (hl : Layout k V T d h)
    (D : offer) (hd : Avoids k (omitted k V T) D) :
    Access k D d 0 h := by
  refine ⟨T,fun _ ↦ V,fun i ↦ (hl.2.1 i).ge,?_,?_,?_,fun _ ↦ hl.1.ge⟩
  · intro i
    exact .constant _ _
  · intro _ i hi j hj _
    exact Finset.disjoint_left.mp (hl.2.2.1 i hi) hj
  intro i c t ht X hx X' he
  exact ⟨rfl,hd i c t ((mem_omitted k _ _ _ _ _).mpr ⟨he.elim id id,ht⟩) X hx⟩

def SmallSet (E : Finset (Address k)) :=
  E.card ≤ 1296 * IntervalBits.band k * (k+1)^4 ∧
  (∀ i j c a b, (i,c,a) ∈ E → (j,c,b) ∈ E → i = j) ∧
    ∀ i c t, (i,c,t) ∈ E → ∃ (u v : Pos) (l : Dig), u ≠ v ∧ cutoff k ≤ l.val ∧
      c = levelRow k (u,v.succ) l ∧ l.val ≤ t.val

theorem small_set (hk : 9 ≤ k) {V : set} {T : Blocks}
    (hl : Layout k V T (twoWidths (atRoot k)) (IntervalBits.band k)) :
    SmallSet k (omitted k V T) := by
  refine ⟨(size_bound k hl).trans ?_,fun _ _ _ _ _ ↦ unique_row k hl,?_⟩
  · have hh : twoWidths (atRoot k) ≤ 18*(k+1) := by
      unfold twoWidths
      have := PrecisionGates.at_root k hk
      omega
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hh) 2)).trans_eq ?_
    ring
  intro i c t he
  obtain ⟨_,u,v,l,_,_,hu,hb,hc,ht⟩ := (mem_omitted k _ _ _ _ _).mp he
  exact ⟨u,v,l,hu,hb,hc,ht⟩

end

section

/-- The locations are fixed independently of the circuit, its degree,
and any LWE assumption. Only the security conclusion uses binary LWE. -/
theorem explicit :
    ∃ E : ∀ i, Finset (Address i), (∀ᶠ i in atTop, SmallSet i (E i)) ∧
      ∀ (_ : Hard twoWidths) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
        (∀ᶠ i in atTop, Avoids i (E i) (D i)) →
          negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
            (publicSamples i) (fresh i) (D i))) := by
  have hx (i : ℕ) : ∃ E : Finset (Address i),
      (∃ V T, Layout i V T (twoWidths (atRoot i)) (IntervalBits.band i)) →
        9 ≤ i → SmallSet i E ∧
          ∀ D : ViewObserver i, Avoids i E D →
            Access i D (twoWidths (atRoot i)) 0 (IntervalBits.band i) := by
    by_cases h : ∃ V T, Layout i V T (twoWidths (atRoot i)) (IntervalBits.band i)
    · obtain ⟨V,T,h⟩ := h
      exact ⟨_,fun _ hi ↦ ⟨small_set i hi h,fixed i h⟩⟩
    exact ⟨∅,fun hh ↦ (h hh).elim⟩
  choose E he using hx
  refine ⟨E,?_,?_⟩
  · filter_upwards [fits,eventually_ge_atTop 9] with i hi hi'
    exact (he i hi hi').1
  intro hl P D hD ha
  apply sparse hl P 0 D hD
  filter_upwards [fits,eventually_ge_atTop 9,ha] with i hi hi' ha'
  rw [Polynomial.eval_zero]
  exact (he i hi hi').2 _ ha'

end

end FormalProof4FHE.LWE.GSWOneCircular.BlockPivots
