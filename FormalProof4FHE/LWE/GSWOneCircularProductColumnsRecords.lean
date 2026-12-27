import FormalProof4FHE.LWE.GSWOneCircularSpareEventsSecurity

/-! # Transferring access to a fixed public and affine transcript -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ProductColumns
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
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open NativeSpan (mass applyRow matrix_kernel)
open NativeMeasure (adjust countAt parity applyBit law)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativeMeasure (Marks Hides self apply_law apply_budget)
open Sketch (accept)
open SquaredBias (expectation_sub)
open NativeOrbit (actual jointly jointly_size agree as_expectation law_eq rotations)
open NativeConditional (gap difference)

open SelectedOrbit (second rotate)
open NativeOrbit (Views key)
open NativePublic (bump)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open IntervalCover.Circuit.Gates.Decode (complement)
open NativeConditional (Secure)

open GSWBinaryRandomization (transformTranscript)
open SparseFlip (randomize)
open ShortOrbit (read invert pair delta change)
open StoredParity.Circuit.Correction.Worst (loss)

open NativePublic (rowMask run pass miss offset)
open NativeShift (shifted)
open NativeMeasure (centered)

open ErasedRows (Off adv)
open IntervalBits (Covered Idle Active digit unitAt)
open NativeHints (penalty)
open FormalProof4FHE.BlockBinary

open Sketch.Rectangle (mix partialScore rawResponse)
open NativeParity (offset_run)

open UniformCover (Free)
open Internal.Shuffle (small_card)
open FreeColumns (Flat fee)

open SpareColumns (Limited Plan Valid Missed Good price miss pieces report risk)
open NativeAux (bits)
open NativeHints (restore)
open LeftoverHash (leftover_hash_lemma)

open FreeColumns (retained)
open SpareColumns (pay piece keep disjoint cover flat paid)
open ProjectedEvents (bill)

open Affine.Digits (active)
open NativeAux (afterAffine)
open UniformCover (rows)
open Sketch.Rectangle.Envelope (depth)
open IntervalBits (band)

/-! ## Checking the bit condition on the original stored inputs -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "Store" => StoredParity.Circuit.View k

local notation "Obs" => HelperEntropy.Observation k

local notation "Col" => Fin (count k)
local notation "ac" => NativeParity.accept

local notation "Slot" => Option (Fin (dimension k))
local notation "inc" => IntervalBits.bump k

local notation "CP" => Fin (count k) × Fin (width k)

variable {h : ℕ}

variable {d : ℕ} {J : Type}

local notation "crossover" => Affine.Digits.active k
local notation "test" => liftObserver (native k) (dimension k) (publicSamples k)
local notation "saved" y:arg X:arg => Affine.Digits.Splice.select k (Affine.Digits.active k) X
  (IntervalCover.Circuit.Gates.Decode.unpack (native k) (publicSamples k) y)

open IntervalBits (word cell)

theorem saved_value (y : Store) (X : Obs) (r : Slot) (c : Col) :
    word k (saved y X) r c =
      if crossover c then word k X r c
      else word k (unpack (native k) (publicSamples k) y) r c := by
  cases r <;> simp only [IntervalBits.word,Affine.Digits.Splice.select,Matrix.of_apply]

theorem word_ext {X Z : Obs} (hf : ∀ (a : Slot) (c : Col), word k X a c = word k Z a c) :
    X = Z := by
  apply Prod.ext
  · apply Matrix.ext
    exact fun i c ↦ hf (some i) c
  · exact funext (fun c ↦ hf none c)

theorem selected (y : Store) (X : Obs) (r : Slot) (p : CP) :
    saved y (X + inc r p.1 p.2.val) =
      if crossover p.1 then saved y X + inc r p.1 p.2.val else saved y X := by
  apply word_ext
  intro a c
  split
  · rw [saved_value,cell,cell,saved_value]
    split_ifs <;> simp_all only [add_zero]; grind
  rw [saved_value,cell,saved_value]
  split_ifs <;> simp_all only [add_zero]; grind

theorem decision (D : offer) (y : Store) (X : Obs) :
    ac (test (afterAffine k D y)) X = ac (test D) (saved y X) := by
  simp only [NativeParity.accept,liftObserver,NativeAux.afterAffine,NativeAux.combined,
    NativeAux.combine,unpack,readView_storeTranscript]

theorem idle (D : offer) (y : Store) (f : (Obs) → J) (j : J) (p : CP)
    (hp : crossover p.1 = false) (r : Slot) :
    Free k (test (afterAffine k D y)) (fun X ↦ f (saved y X)) j p r := by
  intro X _ X' _
  simp only [X',decision,selected,hp,Bool.false_eq_true,ite_false,and_self]

theorem inherit_free (D : offer) (y : Store) (f : (Obs) → J) (j : J) (p : CP)
    (hp : crossover p.1 = true) (r : Slot) (hf : Free k (test D) f j p r) :
    Free k (test (afterAffine k D y)) (fun X ↦ f (saved y X)) j p r := by
  intro X hx X' hm
  have ht : digit k (saved y X) r p.1 p.2.val = false := by
    simpa only [digit,saved_value,hp,ite_true] using hx
  have he : saved y X' = saved y X + inc r p.1 p.2.val := by
    simp only [X',selected,hp,ite_true]
  dsimp only at hm ⊢
  rw [he] at hm
  rw [decision,decision,he]
  exact hf _ ht hm

end

/-! ## Certifying a plan with enough unused rows at every relevant digit -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k

local notation "Obs" => HelperEntropy.Observation k

local notation "CP" => Fin (count k) × Fin (width k)

local notation "SetC" => Finset (Fin (count k))

local notation "pool" h:arg => Option (Limited (dimension k) h)

variable {h : ℕ}

variable {d : ℕ} {J : Type}

local notation "test" => liftObserver (native k) (dimension k) (publicSamples k)

def Supply (D : offer) (f : (Obs) → J) (j : J) (p : CP) (h : ℕ) :=
  Free k (test D) f j p none ∨
    ∃ U : Limited N h, U.val.card = h ∧ ∀ i ∈ U.val, Free k (test D) f j p (some i)

theorem certify [Fintype J] (D : offer) (f : (Obs) → J) (I : J → SetC)
    (hi : ∀ j, (I j).card ≤ d)
    (hs : ∀ j (p : CP), p.1 ∉ I j → cutoff k ≤ p.2.val → Supply k D f j p h) :
    SpareColumns.Access k D d h := by
  have hw (j : J) (p : CP) : ∃ o : pool h,
      (match o with | none => True | some U => U.val.card = h) ∧
      (p.1 ∉ I j → cutoff k ≤ p.2.val →
        match o with
        | none => Free k (test D) f j p none
        | some U => ∀ i ∈ U.val, Free k (test D) f j p (some i)) := by
    by_cases hp : p.1 ∉ I j ∧ cutoff k ≤ p.2.val
    · rcases hs j p hp.1 hp.2 with ht | ⟨U,he,hu⟩
      · exact ⟨none,trivial,fun _ _ ↦ ht⟩
      exact ⟨some U,he,fun _ _ ↦ hu⟩
    exact ⟨none,trivial,fun ha hb ↦ (hp ⟨ha,hb⟩).elim⟩
  choose u ho using hw
  let A : Plan k J d h :=
    ⟨f,fun j ↦ ⟨I j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi j⟩⟩,u⟩
  refine ⟨J,inferInstance,A,fun j p ↦ (ho j p).2,?_⟩
  rintro X ⟨p,U,he,hl⟩
  change u (f X) p = some U at he
  have ht := (ho (f X) p).1
  rw [he] at ht
  exact hl.ne ht

end

end FormalProof4FHE.LWE.GSWOneCircular.ProductColumns
