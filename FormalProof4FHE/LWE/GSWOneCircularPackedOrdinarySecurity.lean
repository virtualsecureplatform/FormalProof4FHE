import FormalProof4FHE.LWE.GSWOneCircularPackedOrdinaryPrefix

/-! # The remaining comparison is a single outer product added to ordinary LWE -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PackedOrdinary
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (rows encode)
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Bridge (prefix_law firstCols)
open PackedTriangle (Plan Ready source)
open Tangent.Twin (fixed)
open OuterPacking (scheme useDim)

/-! ## Comparing the two packed batches using the original observer -/

section

variable (u : AnchoredHint.Range)
local notation "m" => useDim u
variable (X : ∀ i, Plan (useDim u) i)
local notation "R" i:arg => Plan.samples (X i)
local notation "Tag" i:arg s:arg => Plan.tag (X i) s
local notation "wire" i:arg => PackedTriangle.signals (useDim u) i (X i)
local notation "offer" i:arg => PackedTriangle.Input (useDim u) i (X i) → ProbComp Bool
local notation "active" i:arg => PackedTriangle.game (useDim u) i (X i)
local notation "blank" i:arg => PackedTriangle.source (narrow i)
  (0 : Bits (DimFamily.len (useDim u) i) → Fin (Plan.samples (X i)) → ZMod (modulus i))
local notation "adv" i:arg D:arg => advantage (native i) (dimension i) (publicSamples i) (fresh i) D
local notation "judge" i:arg D:arg => PackedTriangle.observer (useDim u) i (X i) D

noncomputable def gap (i : ℕ) (F : offer i) :=
  |score (active i) F - score (blank i) F|

theorem shift_formula (i : ℕ) (F : offer i) :
    gap u X i F =
      |𝔼 s, (score (fixed (narrow i) (R i) s) (F ∘ shift (Tag i s)) -
        score (fixed (narrow i) (R i) s) F)| := by
  rw [gap,PackedTriangle.game,tagged,plain,Finset.expect_sub_distrib]

variable (hx : ∀ᶠ i in atTop, Ready (useDim u) i (X i))
variable (hr : ∀ᶠ i in atTop, Plan.samples (X i) ≤ count i)
include hx hr

theorem close (hl : Hard u.dim) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hd : Small D P) :
    negligible (fun i ↦ ENNReal.ofReal |adv i (D i) - gap u X i (judge i (D i))|) := by
  have h := Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension u.upper hl
  have ht := untagged u (fun i ↦ R i) hl hr (NativeTriangle.budget P) (fun i ↦ judge i (D i))
    ((smaller.and hx).mono fun i hi ↦ PackedTriangle.efficient m i hi.1 _ hi.2 P _ (hd i))
  refine negligible_of_le ?_ (negligible_ofReal_add (PackedTriangle.close m X hx h P D hd) ht)
  intro i
  apply ENNReal.ofReal_le_ofReal
  refine (abs_sub_le _ _ _).trans (add_le_add le_rfl ?_)
  unfold PackedTriangle.bias gap
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left]
  exact le_rfl

theorem circular_iff (hl : Hard u.dim) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal (gap u X i (judge i (D i)))) := by
  constructor
  · intro hc P D hd
    refine negligible_of_le ?_ (negligible_ofReal_add (hc P D hd) (close u X hx hr hl P D hd))
    intro i
    apply ENNReal.ofReal_le_ofReal
    apply sub_le_iff_le_add'.mp
    rw [abs_sub_comm]
    exact le_abs_self _
  intro hc P D hd
  refine negligible_of_le ?_ (negligible_ofReal_add (hc P D hd) (close u X hx hr hl P D hd))
  intro i
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp (le_abs_self _))

theorem sufficient (hl : Hard u.dim)
    (hs : ∀ (P : Polynomial ℕ) (F : ∀ i, offer i),
      (∀ᶠ i in atTop, Mixture (wire i) (F i) (P.eval i)) →
      negligible (fun i ↦ ENNReal.ofReal (gap u X i (F i)))) : Circular := by
  apply (circular_iff u X hx hr hl).mpr
  intro P D hd
  exact hs (NativeTriangle.budget P) (fun i ↦ judge i (D i))
    ((smaller.and hx).mono fun i hi ↦ PackedTriangle.efficient m i hi.1 _ hi.2 P _ (hd i))

end

/-! ## The ordinary binary LWE endpoint for the concrete matrix -/

section

variable (u : AnchoredHint.Range)
local notation "R" i:arg => Plan.samples (scheme u i)
local notation "raw" i:arg => PackedTriangle.Input (useDim u) i (scheme u i)
local notation "wire" i:arg => PackedTriangle.signals (useDim u) i (scheme u i)
local notation "offer" i:arg => PackedTriangle.Input (useDim u) i (scheme u i) → ProbComp Bool
local notation "blank" i:arg => PackedTriangle.source (narrow i)
  (0 : Bits (DimFamily.len (useDim u) i) → Fin (Plan.samples (scheme u i)) → ZMod (modulus i))
local notation "judge" i:arg D:arg => PackedTriangle.observer (useDim u) i (scheme u i) D

theorem enough (i : ℕ) : R i ≤ count i := by
  have ht := AnchoredHint.room i (u.dim i) (u.upper i)
  have hs := OuterPacking.compact u i
  refine le_trans (Nat.mul_le_mul hs hs) (le_trans ?_ ht)
  rw [Nat.choose_two_right,Nat.add_sub_cancel]
  have hp : 1 ≤ u.dim i := by
    apply le_trans _ (u.lower i)
    unfold PrecisionGates.twoWidths
    exact Nat.succ_le_of_lt (by positivity)
  rw [Nat.add_mul,one_mul]
  omega

theorem outer_iff (hl : Hard u.dim) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal (gap u (scheme u) i (judge i (D i)))) :=
  circular_iff u (scheme u) (OuterPacking.ready u) (Eventually.of_forall (enough u)) hl

theorem outer_sufficient (hl : Hard u.dim)
    (hs : ∀ (P : Polynomial ℕ) (F : ∀ i, offer i),
      (∀ᶠ i in atTop, Mixture (wire i) (F i) (P.eval i)) →
      negligible (fun i ↦ ENNReal.ofReal (gap u (scheme u) i (F i)))) : Circular :=
  sufficient u (scheme u) (OuterPacking.ready u) (Eventually.of_forall (enough u)) hl hs

theorem outer_zero (hl : Hard u.dim) (P : Polynomial ℕ) (F : ∀ i, offer i)
    (hf : ∀ᶠ i in atTop, Mixture (wire i) (F i) (P.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal |score (blank i) (F i) - score ($ᵗ raw i) (F i)|) :=
  untagged u (fun i ↦ R i) hl (Eventually.of_forall (enough u)) P F hf

end

end FormalProof4FHE.LWE.GSWOneCircular.PackedOrdinary
