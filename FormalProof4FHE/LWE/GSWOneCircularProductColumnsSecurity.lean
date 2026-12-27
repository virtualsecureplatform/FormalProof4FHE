import FormalProof4FHE.LWE.GSWOneCircularProductColumnsRecords
import FormalProof4FHE.LWE.GSWOneCircularPrecisionGatesDegree
import FormalProof4FHE.LWE.GSWOneCircularMaskCellDimension

/-! # Adaptive reading of product columns in the fresh stored key -/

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

/-! ## Direct criterion on the columns in the original key -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "Store" => StoredParity.Circuit.View k

local notation "Obs" => HelperEntropy.Observation k

local notation "Bit" => Fin (width k)

local notation "CP" => Fin (count k) × Fin (width k)

local notation "SetC" => Finset (Fin (count k))

variable {h : ℕ}

variable {d : ℕ} {J : Type}

local notation "crossover" => Affine.Digits.active k
local notation "test" => liftObserver (native k) (dimension k) (publicSamples k)
local notation "saved" y:arg X:arg => Affine.Digits.Splice.select k (Affine.Digits.active k) X
  (IntervalCover.Circuit.Gates.Decode.unpack (native k) (publicSamples k) y)

/-- Only columns carrying a cross term can exhaust the allowance.
The record and the decision are evaluated on the entire original key. -/
noncomputable def full (D : offer) (f : (Obs) → J) (j : J) (h : ℕ) : SetC :=
  Finset.univ.filter (fun c ↦ crossover c = true ∧
    ∃ t : Bit, cutoff k ≤ t.val ∧ ¬ Free k (test D) f j (c,t) none ∧
      (rows k (test D) f j (c,t)).card < h)

def Access (D : offer) (d h : ℕ) :=
  ∃ (J : Type) (_ : Fintype J) (f : (Obs) → J), ∀ j, (full k D f j h).card ≤ d

theorem supply (D : offer) (y : Store) (f : (Obs) → J) (j : J) (p : CP)
    (hp : p.1 ∉ full k D f j h) (hb : cutoff k ≤ p.2.val) :
    Supply k (afterAffine k D y) (fun X ↦ f (saved y X)) j p h := by
  cases hc : crossover p.1 with
  | false => exact Or.inl (idle k D y f j p hc none)
  | true =>
    by_cases ht : Free k (test D) f j p none
    · exact Or.inl (inherit_free k D y f j p hc none ht)
    have hl : h ≤ (rows k (test D) f j p).card := le_of_not_gt fun he ↦
      hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc,p.2,hb,ht,he⟩)
    obtain ⟨U,hs,he⟩ := Finset.exists_subset_card_eq hl
    refine Or.inr ⟨⟨U,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.le⟩⟩,he,?_⟩
    exact fun i hi ↦ inherit_free k D y f j p hc (some i) (Finset.mem_filter.mp (hs hi)).2

theorem reduce {D : offer} (ha : Access k D d h) (y : Store) :
    SpareColumns.Access k (afterAffine k D y) d h := by
  obtain ⟨J,_,f,hf⟩ := ha
  exact certify k _ (fun X ↦ f (saved y X)) _ hf (supply k D y f)

end

/-! ## The original fresh distribution with reusable correctness -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k

local notation "Obs" => HelperEntropy.Observation k

local notation "Col" => Fin (count k)

local notation "CP" => Fin (count k) × Fin (width k)

local notation "SetC" => Finset (Fin (count k))

variable {h : ℕ}

variable {d : ℕ} {J : Type}

local notation "crossover" => Affine.Digits.active k
local notation "test" => liftObserver (native k) (dimension k) (publicSamples k)

theorem inactive (D : offer) (f : (Obs) → J) (j : J) (c : Col) (hc : crossover c = false) :
    c ∉ full k D f j h := by
  intro ht
  exact Bool.false_ne_true (hc.symm.trans (Finset.mem_filter.mp ht).2.1)

theorem public_free (D : offer) (f : (Obs) → J) (j : J) (a : Fin (publicSamples k)) :
    Fin.castAdd (GSWQuadraticPreimageGSW.columns (native k) N) a ∉ full k D f j h :=
  inactive k D f j _ (Affine.Digits.public_untouched k a)

theorem of_subsets [Fintype J] (D : offer) (f : (Obs) → J) (I : J → SetC)
    (hi : ∀ j, (I j).card ≤ d)
    (ha : ∀ j (p : CP), crossover p.1 = true → p.1 ∉ I j → cutoff k ≤ p.2.val →
      Free k (test D) f j p none ∨ h ≤ (rows k (test D) f j p).card) :
    Access k D d h := by
  refine ⟨J,inferInstance,f,fun j ↦ (Finset.card_le_card ?_).trans (hi j)⟩
  intro c hc
  obtain ⟨ht,b,hb,hn,hs⟩ := (Finset.mem_filter.mp hc).2
  by_contra h'
  exact (ha j (c,b) ht h' hb).elim hn hs.not_ge

end

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (fresh k) d

open PrecisionGates (twoWidths twoWidths_fits)
open Tangent.Clique.Direct.MaskCell.Block.Dimension (raise_dimension)

def Eligible (D : ∀ i, ViewObserver i) :=
  ∀ᶠ i in atTop, Access i (D i) (depth i) (band i)

theorem security (hl : Hard dimension) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hd : Small D P) (ha : Eligible D) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) :=
  SpareEvents.original hl P D hd (ha.mono fun i hi ↦ reduce i hi)

theorem combined (hl : Hard twoWidths) :
    Operational.Reusable fresh ∧ Operational.Through fresh 14 ∧
      ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P → Eligible D →
        negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  obtain ⟨hc,hg⟩ := PrecisionGates.twoWidths_family hl
  exact ⟨hc,hg,security (raise_dimension twoWidths_fits hl)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.ProductColumns
