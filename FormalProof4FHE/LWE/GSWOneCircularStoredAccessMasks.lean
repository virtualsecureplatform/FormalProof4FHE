import FormalProof4FHE.LWE.GSWOneCircularStoredAccessLift

/-! # Criteria at fixed masks on the actual stored observer -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredAccess
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open PairPacking (Meets)

open NativeHints (response body upperPart record observeBody)
open NativeFixedBody (uniform)
open NativeSketch (centered total deviation)
open NativeTag (OnMasks Local)
open NativeBlock (Price)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (gadgetBlock levelRow)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open LabelledBlock (gap)
open PairCertificates (Fractional tail)
open LocalChanges (Bound)
open PairMass (rounds)
open IntervalBits (band)
open PrecisionGates (twoWidths twoWidths_fits)
open FreshCertificates (same detail)
open RareShift (diff)

open FieldBlocks (Design allowance)
open FreshBlockMean (shift move)
open PairCertificates (Admits Reads)
open FieldBlocks (edges)
open PairPacking (Packing)
open SummaryPairs (reaction)

open PackedBlocks (free away chunk Determines Randomized)
open FreshBlockMean (coeff)

open StableChanges (Records fee)

open IntervalCover.Circuit.Gates.Decode (unpack)
open StableKey (Covered Extends)

section

variable {X J : Type} [AddCommGroup X] [Fintype J] (d : J → X)
  {B q δ : ℝ} {f : X → ℝ}

theorem translate_budget (h : WeightedChanges.Budget d q B f) (b : X) :
    WeightedChanges.Budget d q B (fun v ↦ f (b+v)) := by
  obtain ⟨I,hI,A,g,hg,hb,rfl⟩ := h
  refine ⟨I,hI,A,fun i v ↦ g i (b+v),?_,fun _ ↦ hb _,?_⟩
  · intro i
    refine ⟨(hg i).1,?_⟩
    intro j hj v
    simp only [← add_assoc,(hg i).2 j hj]
  funext v
  simp only [Finset.sum_apply]

theorem translate (h : StableChanges.Mixture d q B δ f) (b : X) :
    StableChanges.Mixture d q B δ (fun v ↦ f (b+v)) := by
  obtain ⟨I,hI,μ,g,hg,he⟩ := h
  refine ⟨I,hI,μ,fun i v ↦ g i (b+v),?_,fun _ ↦ he _⟩
  intro i
  obtain ⟨u,hu,hi⟩ := hg i
  exact ⟨_,translate_budget d hu b,fun _ ↦ hi _⟩

end

section

variable (k : ℕ)
local notation "Y" => Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k

local notation "out" => PairBalance.test k

local notation "Table" => Fin (dimension k) × Fin (dimension k) → ZMod (modulus k)

variable (F : Correction.Affine.Body k → ViewObserver k) (T : Finset (Fin (dimension k)))

variable {I : Type} [Fintype I] [Nonempty I] (H : I → Finset (Fin (dimension k)))

variable (D : ViewObserver k)

def AtMasks (q B δ : ℝ) :=
  ∀ A : Mask, StableChanges.Mixture (move k H) q B δ (fun v ↦ out D (A,v))

omit [Nonempty I] in
theorem covered {q B δ : ℝ} (h : AtMasks k H D q B δ) :
    Covered k (translated k D) H q B δ := by
  intro x
  have he := funext (shifted k D x)
  rw [he]
  exact translate _ (h _) _

omit [Nonempty I] in
theorem access {J V : Type} [Fintype J] {E : Y → Y → Prop} {a : Y → J → V}
    {S : J → Set (I × Table)} {q : ℝ} (hq : 0 ≤ q) (hd : Admits E a S (move k H))
    (h : ∀ A : Mask, ∃ U : Y → Finset J, Records E a (fun v ↦ out D (A,v)) U ∧
      ∀ v, out D (A,v) ≠ 0 → RareShift.chance (StableChanges.hit S (U v)) ≤ q) :
    AtMasks k H D q 1 0 := by
  intro A
  obtain ⟨U,hu,hv⟩ := h A
  refine StableChanges.exact_sum _ (StableChanges.budget _ _ _ _ hd hu hq hv ?_)
  intro v
  rw [PairBalance.test,abs_of_nonneg ENNReal.toReal_nonneg]
  apply ENNReal.toReal_le_of_le_ofReal zero_le_one
  rw [ENNReal.ofReal_one]
  exact probOutput_le_one

end

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (fresh k) d

local notation "Sets" i:arg => Finset (Fin (dimension i))

def Uses (k m : ℕ) (D : ViewObserver k) (q B δ : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (H : I → Sets k),
    (∀ i, m ≤ (H i).card) ∧ AtMasks k H D q B δ

theorem security (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P B : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P)
    {q : ℝ} (hq : q < 1/2) {δ : ℕ → ℝ} (hδ : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (hf : ∀ᶠ i in atTop, Uses i (d (atRoot i)) (D i) q ↑(B.eval i) (δ i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  let E (i : ℕ) := translated i (D i) 0
  have he (i : ℕ) : Adv i (E i) = Adv i (D i) := score_eq i (D i)
  simp_rw [← he]
  refine StableKey.security d hd hl (queryPoly P) 1 B E hq hδ ?_
  filter_upwards [hf] with i hi
  obtain ⟨I,hI,hne,H,hm,hu⟩ := hi
  rw [Polynomial.eval_one]
  exact ⟨_,I,hI,hne,H,extends_of_size i H _ P (hD i) hm,covered i H _ hu⟩

theorem exact_security (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P)
    {q : ℝ} (hq : q < 1/2) (hf : ∀ᶠ i in atTop, Uses i (d (atRoot i)) (D i) q 1 0) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  have hn : negligible (fun _ : ℕ ↦ ENNReal.ofReal 0) := by
    simp only [ENNReal.ofReal_zero]
    exact negligible_zero
  exact security d hd hl P 1 D hD hq hn (by simpa using hf)

end

end FormalProof4FHE.LWE.GSWOneCircular.StoredAccess
