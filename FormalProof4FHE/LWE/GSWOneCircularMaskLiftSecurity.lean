import FormalProof4FHE.LWE.GSWOneCircularMaskLiftBound

/-! # Sparse secrets and arbitrary choices of high mask digits -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MaskLift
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
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily split_low split_large bits_fit scale_power scales)
open HelperEntropy (modulus_split)
open Recycle (rows encode)
open TableSeed (charge table Masks Errors Bounded)
open PrecisionGates (twoWidths twoWidths_fits)

/-! ## Binary LWE security of the common base, uniformly over placements -/

section

variable (m : DimFamily) {S R : ℕ → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (R i)]
    [∀ i, Nonempty (R i)] (X : ∀ i, S i → Bits (m.len i))
    (A U : ∀ i, S i → R i → Masks m i) (f : ∀ i, S i → R i → Errors m i)
local notation "adv" i:arg D:arg =>
  advantage (native i) (dimension i) (publicSamples i) (fresh i) D
local notation "scoreAt" i:arg D:arg =>
  average m i (X i) (A i) (U i) (f i) (BareTriangle.observer m i D)
local notation "pen" i:arg D:arg x:arg =>
  SparseBlank.error i (BareTriangle.test m i D) (Core.pad (NativeTriangle.split m i) (X i x))

def Cheap := negligible (fun i ↦ ENNReal.ofReal (bill m i (A i)))

theorem ordinary (hl : Hard twoWidths) (hx : BareTriangle.Ready m X)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hd : Small D P) :
    negligible (fun i ↦ ENNReal.ofReal (𝔼 x, pen i (D i) x)) := by
  obtain ⟨δ,he,hu⟩ := BinaryAux.transfer twoWidths twoWidths_fits hl
    (SparseFlip.budget (BareTriangle.budget P))
  refine negligible_of_eventuallyLE ?_ (SparseBlank.price_small he)
  filter_upwards [hu,hx] with i hi hr
  obtain ⟨_,j,L,ha,hs⟩ := hr
  apply ENNReal.ofReal_le_ofReal
  simp only [hs]
  exact SparseBlank.sparse i (BareTriangle.budget P) hi L ha.1 ha.2.1 (fun _ ↦ ())
    (by simpa only [Fintype.card_unit] using ha.2.2) (fun _ ↦ BareTriangle.test m i (D i))
    (fun _ ↦ BareTriangle.gates m i P _ (hd i))

theorem concentrated (hl : Hard twoWidths) (hx : BareTriangle.Ready m X)
    (ha : Cheap m A)
    (hu : ∀ᶠ i in atTop, ∀ x r, Fits (X i x) (U i x r))
    (hf : ∀ᶠ i in atTop, ∀ x r, Bounded m i (f i x r))
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hd : Small D P) :
    negligible (fun i ↦ ENNReal.ofReal
      (deviation m i (X i) (A i) (U i) (f i) (D i))) := by
  unfold Cheap at ha
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (negligible_ofReal_add ha ha)
    (negligible_ofReal_add SparseFlip.small_loss (ordinary m X hl hx P D hd)))
  filter_upwards [smaller,NativeTriangle.narrow_eventually,hx,hu,hf] with i hi he hx' hu' hf'
  let _ := hx'.1
  exact ENNReal.ofReal_le_ofReal (finite m i _ _ _ _ hi he (D i) hu' hf')

theorem close (hl : Hard twoWidths) (hx : BareTriangle.Ready m X)
    (ha : Cheap m A)
    (hu : ∀ᶠ i in atTop, ∀ x r, Fits (X i x) (U i x r))
    (hf : ∀ᶠ i in atTop, ∀ x r, Bounded m i (f i x r))
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hd : Small D P) :
    negligible (fun i ↦ ENNReal.ofReal
      (abs (adv i (D i) - |scoreAt i (D i)|))) := by
  have hb := NativeFlip.zero_to_ideal
    (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension twoWidths_fits hl) P D hd
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hb
    (concentrated m X A U f hl hx ha hu hf P D hd))
  filter_upwards [hx] with i hi
  let _ := hi.1
  exact ENNReal.ofReal_le_ofReal (compare m i _ _ _ _ (D i))

end

/-! ## Equivalence and sufficient comparison on the two tables -/

section

variable (m : DimFamily) {S R : ℕ → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (R i)]
    [∀ i, Nonempty (R i)] (X : ∀ i, S i → Bits (m.len i))
    (A U : ∀ i, S i → R i → Masks m i) (f : ∀ i, S i → R i → Errors m i)
local notation "reader" i:arg D:arg => BareTriangle.observer m i D
local notation "scoreAt" i:arg D:arg =>
  average m i (X i) (A i) (U i) (f i) (BareTriangle.observer m i D)

theorem circular_iff (hl : Hard twoWidths) (hx : BareTriangle.Ready m X)
    (ha : Cheap m A)
    (hu : ∀ᶠ i in atTop, ∀ x r, Fits (X i x) (U i x r))
    (hf : ∀ᶠ i in atTop, ∀ x r, Bounded m i (f i x r)) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal |scoreAt i (D i)|) := by
  constructor
  · intro hc P D hd
    refine negligible_of_le ?_ (negligible_ofReal_add (hc P D hd)
      (close m X A U f hl hx ha hu hf P D hd))
    intro i
    apply ENNReal.ofReal_le_ofReal
    apply sub_le_iff_le_add'.mp
    rw [abs_sub_comm]
    exact le_abs_self _
  intro hc P D hd
  refine negligible_of_le ?_ (negligible_ofReal_add (hc P D hd)
    (close m X A U f hl hx ha hu hf P D hd))
  intro i
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp (le_abs_self _))

def Secure :=
  ∀ (P : Polynomial ℕ) (F : ∀ i, NativeTriangle.Table m i → ProbComp Bool),
    (∀ᶠ i in atTop, Mixture (NativeTriangle.signals m i) (F i) (P.eval i)) →
    negligible (fun i ↦ ENNReal.ofReal |average m i (X i) (A i) (U i) (f i) (F i)|)

theorem sufficient (hl : Hard twoWidths) (hx : BareTriangle.Ready m X)
    (ha : Cheap m A)
    (hu : ∀ᶠ i in atTop, ∀ x r, Fits (X i x) (U i x r))
    (hf : ∀ᶠ i in atTop, ∀ x r, Bounded m i (f i x r))
    (hs : Secure m X A U f) : Circular := by
  apply (circular_iff m X A U f hl hx ha hu hf).mpr
  intro P D hd
  exact hs (NativeTriangle.budget (SparseFlip.budget P))
    (fun i ↦ reader i (D i)) (smaller.mono fun i hi ↦ BareTriangle.efficient m i hi P _ (hd i))

end

/-! ## Uniform low digits with arbitrary upper mask choices -/

section

variable (m : DimFamily) {S : ℕ → Type} [∀ i, Fintype (S i)]
variable (X : ∀ i, S i → Bits (m.len i))
local notation "obs" i:arg D:arg => BareTriangle.observer m i D
variable (A : ∀ i, S i → Masks m i → Masks m i)
variable (f : ∀ i, S i → Masks m i → Errors m i)

def Low :=
  ∀ᶠ i in atTop, ∀ x r, TableSeed.digits (2^(scale i + atRoot i)) (A i x r) =
    TableSeed.digits (2^(scale i + atRoot i)) r

theorem cheap (ha : Low m A) : Cheap m A := by
  refine negligible_of_eventuallyLE ?_ (NativeTriangle.cost_small m)
  filter_upwards [ha,smaller] with i hi hk
  apply ENNReal.ofReal_le_ofReal
  have he (x r) : charge m i (A i x r) = charge m i r := by
    simp only [TableSeed.charge,TableSeed.realCost,hi]
  rw [bill]
  simp_rw [he]
  by_cases hn : Nonempty (S i)
  · rw [Finset.expect_const Finset.univ_nonempty]
    exact uniform_charge m i hk
  have : IsEmpty (S i) := not_nonempty_iff.mp hn
  simp only [Finset.univ_eq_empty,Finset.expect_empty]
  exact (Finset.expect_nonneg fun _ _ ↦ by
    unfold TableSeed.charge Reduction.loss
    exact add_nonneg (add_nonneg (by positivity) (TableSeed.nonneg _))
      (by positivity)).trans (uniform_charge m i hk)

theorem linear_iff (hl : Hard twoWidths) (hx : BareTriangle.Ready m X)
    (ha : Low m A) (hf : ∀ᶠ i in atTop, ∀ x r, Bounded m i (f i x r))
    (o : ∀ i, Oriented.Plan (m.len i)) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal |average m i (X i) (A i)
        (fun x _ ↦ linear (X i x) (o i)) (f i) (obs i (D i))|) :=
  circular_iff m X A _ f hl hx (cheap m A ha)
    (Eventually.of_forall fun _ _ _ ↦ linear_fits _ _) hf

theorem sparse_iff (hl : Hard twoWidths) (hx : BareTriangle.Ready m X)
    (ha : Low m A) (hf : ∀ᶠ i in atTop, ∀ x r, Bounded m i (f i x r)) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal |average m i (X i) (A i)
        (fun x _ ↦ sparse (X i x)) (f i) (obs i (D i))|) :=
  circular_iff m X A _ f hl hx (cheap m A ha)
    (Eventually.of_forall fun _ _ _ ↦ sparse_fits _) hf

end

section

open ChoiceTable (blocks key admissible)

variable (l : ℕ)
local notation "T" i:arg => Masks (blocks l) i
local notation "Y" i:arg => Errors (blocks l) i
local notation "F" i:arg D:arg => BareTriangle.observer (blocks l) i D

theorem block (hl : Hard twoWidths) (h : 1 ≤ l) (ht : l ≤ 4)
    (A : ∀ i, ChoiceTable.Input l i → T i → T i) (ha : Low (blocks l) A)
    (f : ∀ i, ChoiceTable.Input l i → T i → Y i)
    (hf : ∀ᶠ i in atTop, ∀ x r, Bounded (blocks l) i (f i x r)) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal |average (blocks l) i (key l i) (A i)
        (fun x _ ↦ sparse (key l i x)) (f i) (F i (D i))|) :=
  sparse_iff _ _ A f hl (admissible _ h ht) ha hf

end

end FormalProof4FHE.LWE.GSWOneCircular.MaskLift
