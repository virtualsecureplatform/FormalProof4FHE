import FormalProof4FHE.LWE.GSWOneCircularOmissionTestsSecurity

/-! # Changing high mask bits while preserving the observation -/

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

/-! ## Which native columns need an omitted mask entry -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Pub" => publicSamples k
local notation "Q" => ZMod (modulus k)
local notation "Cols" => Fin (count k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Pos" => Fin (dimension k)
local notation "Dig" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "obs" => HelperEntropy.Observation k
local notation "View" => StoredParity.Circuit.View k
local notation "save" => storeTranscript (native k) (n := N) (p := Pub)

local notation "set" => Finset (Fin (dimension k))

local notation "Slots" => Fin (count k) → Finset (Fin (dimension k))
local notation "Missing" => StoredParity.Circuit.View k → Fin (count k) → Finset (Fin (dimension k))

local notation "z" => (2 : ZMod (modulus k))

def Needed (T : set) (c : Cols) :=
  ∃ (i j : Pos) (b : Dig), i ∈ T ∧ j ∈ T ∧ i ≠ j ∧ cutoff k ≤ b.val ∧
    c = levelRow k (i,j.succ) b

def Change (T : set) (c : Cols) (a : Q) :=
  ∃ (i j : Pos) (b : Dig), i ∈ T ∧ j ∈ T ∧ i ≠ j ∧ cutoff k ≤ b.val ∧
    c = levelRow k (i,j.succ) b ∧ a = -(z^b.val)

theorem needed {T : set} {c : Cols} {a : Q} (h : Change k T c a) : Needed k T c := by
  obtain ⟨i,j,b,hi,hj,he,hl,hc,_⟩ := h
  exact ⟨i,j,b,hi,hj,he,hl,hc⟩

theorem change (T : set) (s : Ks) (c : Cols) (h : upperPart k T s c ≠ 0) :
    Change k T c (upperPart k T s c) := by
  revert h
  refine NativeRecord.columns k
    (fun c ↦ upperPart k T s c ≠ 0 → Change k T c (upperPart k T s c)) ?_ ?_ ?_ c
  · intro i hx
    exact (hx (upper_public k T s i)).elim
  · intro i b hx
    exact (hx (upper_elsewhere k T s (i,0) b (by simp [internal]))).elim
  intro i j b hx
  by_cases he : internal k T (i,j.succ)
  · obtain ⟨hi,hj,hij⟩ : i ∈ T ∧ j ∈ T ∧ i ≠ j := by simpa [internal] using he
    have hp := upper_pair k T s i j b hi hj hij
    rw [hp] at hx ⊢
    split at hx
    next ht => exact ⟨i,j,b,hi,hj,hij,ht.1,rfl,ite_eq_left ht⟩
    exact (hx rfl).elim
  exact (hx (upper_elsewhere k T s _ _ he)).elim

/-- The reported entries may be changed by the specified gadget amounts.
No restrictions apply to the responses, the public key or unlisted columns. -/
def Unused (T : set) (L : Missing) (D : offer) :=
  ∀ (X : obs) (B : Mask),
    (∀ i c, B i c ≠ 0 → i ∈ L (save X) c ∧ Change k T c (B i c)) →
      L (save (X - (B,0))) = L (save X) ∧ test k D X = test k D (X - (B,0))

def Covered (T : set) (s : Ks) (R₀ : Slots) :=
  ∀ c, Needed k T c → ∃ i ∈ R₀ c, s i = true

end

/-! ## Assigning the omitted terms to unobserved entries -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Q" => ZMod (modulus k)
local notation "Cols" => Fin (count k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Pos" => Fin (dimension k)
local notation "View" => StoredParity.Circuit.View k

local notation "set" => Finset (Fin (dimension k))

local notation "Slots" => Fin (count k) → Finset (Fin (dimension k))
local notation "Missing" => StoredParity.Circuit.View k → Fin (count k) → Finset (Fin (dimension k))

theorem possible (T : set) (s : Ks) (U : Slots) (h : Covered k T s U) :
    ∃ B : Mask, binaryEmbed s ᵥ* B = upperPart k T s ∧
      ∀ i c, B i c ≠ 0 → i ∈ U c ∧ Change k T c (B i c) := by
  have per (c : Cols) : ∃ f : Pos → Q, binaryEmbed s ⬝ᵥ f = upperPart k T s c ∧
      ∀ i, f i ≠ 0 → i ∈ U c ∧ Change k T c (f i) := by
    by_cases hz : upperPart k T s c = 0
    · refine ⟨0,?_,fun i hi ↦ (hi rfl).elim⟩
      rw [hz,dotProduct_zero]
    have hc := change k T s c hz
    obtain ⟨i,hi,hs⟩ := h c (needed k hc)
    refine ⟨Pi.single i (upperPart k T s c),?_,?_⟩
    · rw [dotProduct_single]
      simp [binaryEmbed,hs]
    intro j hj
    by_cases he : j = i
    · subst j
      rw [Pi.single_eq_same]
      exact ⟨hi,hc⟩
    exact (hj (Pi.single_eq_of_ne he _)).elim
  choose f hf using per
  exact ⟨Matrix.of (fun i c ↦ f c i), funext fun c ↦ (hf c).1, fun i c ↦ (hf c).2 i⟩

theorem stable (T : set) (D : offer) (L : Missing) (hl : Unused k T L D)
    (p : Ks → View → Prop) (hp : ∀ s v, ¬ p s v → Covered k T s (L v)) :
    ∃ B : Ks → View → Mask, ∀ s, Stable k D s (upperPart k T s) (p s) (B s) := by
  have total (s : Ks) (U : Slots) : ∃ B : Mask, Covered k T s U →
      binaryEmbed s ᵥ* B = upperPart k T s ∧
        ∀ i c, B i c ≠ 0 → i ∈ U c ∧ Change k T c (B i c) := by
    by_cases h : Covered k T s U
    · obtain ⟨B,hB⟩ := possible k T s U h
      exact ⟨B,fun _ ↦ hB⟩
    exact ⟨0,fun hc ↦ (h hc).elim⟩
  choose B hB using total
  refine ⟨fun s v ↦ B s (L v),?_⟩
  intro s X hx
  obtain ⟨he,hu⟩ := hB s _ (hp s _ hx)
  obtain ⟨hr,ht⟩ := hl X _ hu
  exact ⟨he,congrArg (B s) hr,ht⟩

end

/-! ## All digits strictly below the gadget level can be retained -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "Pub" => publicSamples k
local notation "Cols" => Fin (count k)
local notation "Pos" => Fin (dimension k)
local notation "Dig" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "obs" => HelperEntropy.Observation k
local notation "View" => StoredParity.Circuit.View k
local notation "save" => storeTranscript (native k) (n := N) (p := Pub)

local notation "set" => Finset (Fin (dimension k))

local notation "Missing" => StoredParity.Circuit.View k → Fin (count k) → Finset (Fin (dimension k))

def Affected (T : set) (c : Cols) (t : Dig) :=
  ∃ (i j : Pos) (b : Dig), i ∈ T ∧ j ∈ T ∧ i ≠ j ∧ cutoff k ≤ b.val ∧
    c = levelRow k (i,j.succ) b ∧ b.val ≤ t.val

/-- The trace and decision may use every response and every mask bit
except those of a reported entry at or above the level of its column. -/
def ReadsLow (T : set) (L : Missing) (D : offer) :=
  ∀ X X' : obs, X'.2 = X.2 →
    (∀ i c (t : Dig), ¬ (i ∈ L (save X) c ∧ Affected k T c t) →
      IntervalBits.bitAt k (X'.1 i c) t.val = IntervalBits.bitAt k (X.1 i c) t.val) →
    L (save X') = L (save X) ∧ test k D X = test k D X'

theorem unused {T : set} {D : offer} {L : Missing} (h : ReadsLow k T L D) :
    Unused k T L D := by
  intro X B hb
  apply h
  · exact sub_zero X.2
  intro i c t ht
  change IntervalBits.bitAt k (X.1 i c - B i c) t.val = _
  by_cases hz : B i c = 0
  · rw [hz,sub_zero]
  obtain ⟨hi,j,l,a,hj,hl,hne,ha,he,hb⟩ := hb i c hz
  have hlt : t.val < a.val := lt_of_not_ge fun hat ↦
    ht ⟨hi,j,l,a,hj,hl,hne,ha,he,hat⟩
  rw [hb,sub_neg_eq_add,IntervalBits.bit_add k _ a.isLt t.isLt]
  exact Nat.testBit_two_pow_add_gt hlt _

end

end FormalProof4FHE.LWE.GSWOneCircular.HiddenEntries
