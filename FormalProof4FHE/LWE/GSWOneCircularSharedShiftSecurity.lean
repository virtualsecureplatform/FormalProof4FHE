import FormalProof4FHE.LWE.GSWOneCircularSharedShiftDisclosure

/-! # Full fresh GSW security and joint disclosure -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SharedShift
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
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open NativePublic (run)
open NativeParity (accept)
open Tangent.Clique.Direct
open NativeShift (shifted shifted_gates shift_ideal)
open MaskCoins (stamp phase signal assign assign_at assign_out coins coins_at)
open StoredParity.Circuit (Circular)

/-! ## The independent branch and adaptive disclosure bounds -/

section

open PrecisionGates (twoWidths twoWidths_fits)
open Operational (Reusable)
open Tangent.Clique.Direct.MaskCell.Block.Dimension (raise_dimension)
local notation "ListAt" i:arg l:arg => Fin l ↪ Fin (dimension i)

variable {l : ℕ → ℕ}
abbrev Reader (l : ℕ → ℕ) := ∀ i, Bits (l i) → ViewObserver i
abbrev Layout (l : ℕ → ℕ) := ∀ i, Fin (l i) ↪ Fin (dimension i)

def SmallAt (P : Polynomial ℕ) (D : Reader l) :=
  ∀ i w, Mixture (StoredParity.Circuit.wires i) (D i w) (P.eval i)

def Enough (d l : ℕ → ℕ) := ∀ᶠ i in atTop, 3*(d (atRoot i)+i) ≤ l i

def Secure (L : Layout l) :=
  ∀ (P : Polynomial ℕ) (D : Reader l), SmallAt P D →
    negligible (fun i ↦ ENNReal.ofReal (gap i (L i) (D i)))

theorem random_bound (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (L : Layout l) (h : Enough d l) (P : Polynomial ℕ) (D : Reader l) (hD : SmallAt P D) :
    negligible (fun i ↦ ENNReal.ofReal |independent i (L i) (D i) - baseline i (D i)|) := by
  obtain ⟨ε,hε,he⟩ := RowSwap.price d hd hl (queryPoly P) 1
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add hε DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [he,h] with i hi ht
  rw [Polynomial.eval_one] at hi
  exact ENNReal.ofReal_le_ofReal (separate i P hi.2 hi.1 (L i) ht (D i) (hD i))

theorem used_bound (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (L : Layout l) (h : ℕ → ℕ) (hh : Enough d h) (P H : Polynomial ℕ)
    (D : Reader l) (hr : ∀ᶠ i in atTop, Reads i (h i) (H.eval i) (P.eval i) (fun _ ↦ D i)) :
    negligible (fun i ↦ ENNReal.ofReal |shared i (L i) (D i) - baseline i (D i)|) := by
  obtain ⟨ε,hε,he⟩ := RowSwap.price d hd hl (queryPoly P) H
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add hε DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [he,hh,hr] with i hi ht hx
  exact ENNReal.ofReal_le_ofReal (observed i P hi.2 hi.1 (L i) ht (D i) hx)

theorem upper_gap (k : ℕ) {m : ℕ} (T : ListAt k m) (F : Bits m → ViewObserver k) :
    gap k T F ≤ |shared k T F - baseline k F| + |independent k T F - baseline k F| := by
  rw [abs_sub_comm (independent k T F)]
  exact abs_sub_le _ _ _

theorem hidden (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (L : Layout l) (h : Enough d l) (t : ℕ → ℕ) (ht : Enough d t) (P H : Polynomial ℕ)
    (D : Reader l) (hD : SmallAt P D)
    (hr : ∀ᶠ i in atTop, Reads i (t i) (H.eval i) (P.eval i) (fun _ ↦ D i)) :
    negligible (fun i ↦ ENNReal.ofReal (gap i (L i) (D i))) :=
  negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (upper_gap i _ _))
    (negligible_ofReal_add (used_bound d hd hl L t ht P H D hr)
      (random_bound d hd hl L h P D hD))

end

/-! ## The joint game characterizes circular security -/

section

open PrecisionGates (twoWidths twoWidths_fits)
open Operational (Reusable)
open Tangent.Clique.Direct.MaskCell.Block.Dimension (raise_dimension)

variable {l : ℕ → ℕ}
theorem of_circular (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (L : Layout l) (h : Enough d l) (hc : Circular) : Secure L := by
  intro P D hD
  have he (i : ℕ) : ∃ r, |shared i (L i) (D i) - baseline i (D i)| ≤
      NativeProtocol.realGap i (moved i (L i) r (D i r)) := by
    obtain ⟨r,_,hr⟩ := Finset.exists_max_image Finset.univ
      (fun r ↦ NativeProtocol.realGap i (moved i (L i) r (D i r))) Finset.univ_nonempty
    exact ⟨r,(upper i _ _).trans (Finset.expect_le Finset.univ_nonempty hr)⟩
  choose r hr using he
  let E := fun i ↦ moved i (L i) (r i) (D i (r i))
  have hE : Small E (queryPoly P) := fun i ↦ shifted_gates i P _ (hD i (r i)) _
  have hu : negligible (fun i ↦ ENNReal.ofReal |shared i (L i) (D i) - baseline i (D i)|) :=
    negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (hr i))
      (NativeFlip.real_to_ideal (raise_dimension hd hl) hc _ E hE)
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (upper_gap i _ _))
    (negligible_ofReal_add hu (random_bound d hd hl L h P D hD))

theorem circular_of_secure (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (L : Layout l) (h : Enough d l) (hr : Secure L) : Circular := by
  intro P D hD
  let F : Reader l := fun i ↦ undo i (L i) (D i)
  have hf : SmallAt (queryPoly P) F := fun i r ↦ undo_size i P _ _ (hD i) r
  have hu : negligible (fun i ↦ ENNReal.ofReal (NativeProtocol.realGap i (D i))) :=
    negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp
      (abs_le.mp (distance i (L i) (D i))).2))
      (negligible_ofReal_add (random_bound d hd hl L h (queryPoly P) F hf)
        (hr (queryPoly P) F hf))
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (NativeProtocol.original_gap i _))
    (negligible_ofReal_add hu (NativeFlip.zero_to_ideal (raise_dimension hd hl) P D hD))

theorem circular_iff (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (L : Layout l) (h : Enough d l) : Circular ↔ Secure L :=
  ⟨of_circular d hd hl L h,circular_of_secure d hd hl L h⟩

def small (i : ℕ) := min (55*i/2) (dimension i)

def first : Layout small := fun _ ↦ Fin.castLEEmb (min_le_right _ _)

def all : Layout dimension := fun _ ↦ Function.Embedding.refl _

theorem small_ok : Enough twoWidths small := by
  filter_upwards [RequestPairs.linear_bound,ControlSlots.available] with i hi ht
  obtain ⟨f⟩ := ht
  have h := Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at h
  unfold small
  omega

theorem all_ok : Enough twoWidths dimension := by
  filter_upwards [small_ok] with i hi
  exact hi.trans (min_le_right _ _)

theorem linear_iff (hl : Hard twoWidths) : Circular ↔ Secure first :=
  circular_iff twoWidths twoWidths_fits hl first small_ok

theorem all_iff (hl : Hard twoWidths) : Circular ↔ Secure all :=
  circular_iff twoWidths twoWidths_fits hl all all_ok

theorem linear_hidden (hl : Hard twoWidths) (P H : Polynomial ℕ)
    (D : Reader dimension) (hd : SmallAt P D)
    (hr : ∀ᶠ i in atTop, Reads i (small i) (H.eval i) (P.eval i) (fun _ ↦ D i)) :
    Reusable fresh ∧ negligible (fun i ↦ ENNReal.ofReal (gap i (all i) (D i))) :=
  ⟨(PrecisionGates.twoWidths_family hl).1,
    hidden twoWidths twoWidths_fits hl all all_ok small small_ok P H D hd hr⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.SharedShift
