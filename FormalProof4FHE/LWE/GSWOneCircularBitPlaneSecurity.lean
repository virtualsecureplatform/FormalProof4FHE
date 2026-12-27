import FormalProof4FHE.LWE.GSWOneCircularBitPlaneComparison

/-! # Summaries and communication about high bits in a single mask column -/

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

/-! ## Compression and communication about one actual mask bit per row -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k

local notation "set" => Finset (Fin (dimension k))

local notation "Replies" => Bits (dimension k) → StoredParity.Circuit.Correction.Affine.Body k
local notation "Masks" => Bits (dimension k) → PlantedMasks.Mask k

open HiddenEntries (Affected)

theorem rank_cost {n : ℕ} {I : Type} [Fintype I] (f : Bits n → I → ℝ)
    (g : Bits n → I) :
    (Matrix.of (fun s x ↦ f s (g x))).rank ≤ Fintype.card I := by
  let B : Matrix I (Bits n) ℝ := Matrix.of fun i x ↦ if g x = i then 1 else 0
  have he : Matrix.of (fun s x ↦ f s (g x)) = Matrix.of f * B := by
    ext s x
    simp [Matrix.mul_apply,B]
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

def Rank (T : set) (D : offer) (h : ℕ) :=
  ∀ c t, Affected k T c t → ∃ b, b + 2*h ≤ N ∧
    ∀ A : Masks, Varies k c t.val A → ∀ y : Replies,
      (Matrix.of (fun s x ↦ test k D (A x,y s))).rank ≤ 2^b

def Compressed (T : set) (D : offer) (h : ℕ) :=
  ∀ c t, Affected k T c t → ∃ b, b + 2*h ≤ N ∧
    ∀ A : Masks, Varies k c t.val A → ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ 2^b ∧
      ∃ (g : Ks → I) (f : I → Y → ℝ), ∀ x v, test k D (A x,v) = f (g x) v

def Protocol (T : set) (D : offer) (h : ℕ) :=
  ∀ c t, Affected k T c t → ∃ b, b + 2*h ≤ N ∧
    ∀ A : Masks, Varies k c t.val A →
      NativeSparse.Random 1 b (fun (v : Y) x ↦ test k D (A x,v))

theorem rank {T : set} {D : offer} {h : ℕ} (hc : Compressed k T D h) : Rank k T D h := by
  intro c t ht
  obtain ⟨b,hb,he⟩ := hc c t ht
  refine ⟨b,hb,?_⟩
  intro A ha y
  obtain ⟨I,hI,hi,g,f,hh⟩ := he A ha
  simp only [hh]
  exact (rank_cost (fun s i ↦ f i (y s)) g).trans hi

theorem via_rank {T : set} {D : offer} {h : ℕ} (hr : Rank k T D h) :
    Required k T (test k D) h := by
  intro c t ht
  obtain ⟨b,hb,he⟩ := hr c t ht
  refine ⟨b,hb,?_⟩
  intro A ha y
  refine (energy_rank _ (fun _ _ ↦ DigitSlice.unit k D _)).trans ?_
  exact_mod_cast he A ha y

theorem via_protocol {T : set} {D : offer} {h : ℕ} (hp : Protocol k T D h) :
    Required k T (test k D) h := by
  intro c t ht
  obtain ⟨b,hb,he⟩ := hp c t ht
  exact ⟨b,hb,fun A ha y ↦ NativeDiagonal.random_energy ((he A ha).pull y id)⟩

end

/-! ## An arbitrary function of the actual bit vector across the mask rows -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Cols" => Fin (count k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Dig" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))

local notation "set" => Finset (Fin (dimension k))

local notation "W" => width k

open HiddenEntries (Affected)

def vector (A : Mask) (c : Cols) (t : Dig) : Ks := fun i ↦ bitAt k (A i c) t.val

def SameOutside (c : Cols) (t : Dig) (A B : Mask) :=
  ∀ i d (l : Fin W), ¬ (d = c ∧ l.val = t.val) →
    bitAt k (A i d) l.val = bitAt k (B i d) l.val

/-- At each indicated bit position, an arbitrary summary of the vector
of all mask bits at this position suffices. Every other mask bit and
the complete response can be used with the summary. -/
def Summarized (T : set) (D : offer) (h : ℕ) :=
  ∀ c t, Affected k T c t → ∃ b, b + 2*h ≤ N ∧ ∃ code : Ks → Bits b,
    ∀ A B : Mask, SameOutside k c t A B → code (vector k A c t) = code (vector k B c t) →
      ∀ y : Y, test k D (A,y) = test k D (B,y)

theorem compressed {T : set} {D : offer} {h : ℕ} (hr : Summarized k T D h) :
    Compressed k T D h := by
  intro c t ht
  obtain ⟨b,hb,code,he⟩ := hr c t ht
  refine ⟨b,hb,?_⟩
  intro A ha
  let g (x : Ks) := code (vector k (A x) c t)
  refine ⟨Bits b,inferInstance,by simp,g,fun j y ↦ test k D (A (Function.invFun g j),y),?_⟩
  intro x y
  exact he _ _ (ha x _) (Function.invFun_eq (f := g) ⟨x,rfl⟩).symm y

end

section

variable (hl : Hard twoWidths) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P)
include hl hD

theorem low_rank (hc : ∀ᶠ i in atTop, ∃ T : Finset (Fin (dimension i)),
    twoWidths (atRoot i) ≤ T.card ∧ Rank i T (D i) (IntervalBits.band i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply family twoWidths twoWidths_fits hl P _ IntervalBits.decay D hD
  filter_upwards [hc] with i hi
  obtain ⟨T,ht,hr⟩ := hi
  exact ⟨T,ht,via_rank i hr⟩

theorem summary (hc : ∀ᶠ i in atTop, ∃ T : Finset (Fin (dimension i)),
    twoWidths (atRoot i) ≤ T.card ∧ Summarized i T (D i) (IntervalBits.band i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply low_rank hl P D hD
  filter_upwards [hc] with i hi
  obtain ⟨T,ht,hr⟩ := hi
  exact ⟨T,ht,rank i (compressed i hr)⟩

theorem interactive (hc : ∀ᶠ i in atTop, ∃ T : Finset (Fin (dimension i)),
    twoWidths (atRoot i) ≤ T.card ∧ Protocol i T (D i) (IntervalBits.band i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply family twoWidths twoWidths_fits hl P _ IntervalBits.decay D hD
  filter_upwards [hc] with i hi
  obtain ⟨T,ht,hr⟩ := hi
  exact ⟨T,ht,via_protocol i hr⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.BitPlane
