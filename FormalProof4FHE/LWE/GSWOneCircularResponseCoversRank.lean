import FormalProof4FHE.LWE.GSWOneCircularNeighborPanelsSecurity

/-! # Low rank in a neighborhood of each response -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ResponseCovers
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (aux)
open FreeSet (amount)
open NativeSketch (centered)
open NativeTag (OnMasks)
open NativeHints (response)
open NeighborPanels (Budget Enough)

/-! ## Reading a different mask function at each response in a cover -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "m" => amount k
local notation "offer" => ViewObserver k
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "Y" => Affine.Body k
local notation "Ks" => Bits (dimension k)
local notation "Col" => Fin (count k)
local notation "Mask" => PlantedMasks.Mask k
local notation "sets" => PositiveSet.sets k
local notation "Idx" => {A // A ∈ PositiveSet.sets k}
local notation "array" =>
  Affine.Body k → Bits (dimension k) → {A // A ∈ PositiveSet.sets k} → PlantedMasks.Mask k → ℝ
local notation "cover" => Affine.Body k → Finset (Affine.Body k)
local notation "corr" A:arg => ActiveProducts.correction k (Subtype.val A)
local notation "plus" => (fun (_ : Bits (dimension k)) (_ : Finset (Fin (dimension k)))
  (_ : Fin (dimension k)) ↦ true)

/-- All centers in the same neighborhood may have different values.
Only the rank in a single mask column is charged. -/
noncomputable def matrix (F : offer) (T : Finset Y) (c : Col) (j : ℕ) (X : Mask) :
    Matrix T Ks ℝ :=
  Matrix.of fun y u ↦ centered k F y.val (X + (RowColumn.change k c j u 0).1)

def Local (F : offer) (C : cover) :=
  ∀ x, x ∈ C x ∧ ∀ c j X, (matrix k F (C x) c j X).rank + 1 ≤ K^m

/-- Undo the shift when the result belongs to this neighborhood.
Any other row may repeat the centered function at x. -/
noncomputable def pick (C : cover) (x : Y) (A : Idx) :=
  if x + corr A ∈ C x then x + corr A else x

noncomputable def fill (F : offer) (C : cover) : array :=
  fun x _ A ↦ centered k F (pick k C x A)

theorem ready (P : Polynomial ℕ) (F : offer) (hf : OnMasks k F (P.eval k))
    {C : cover} (hl : Local k F C) :
    Budget k P (fill k F C) := by
  intro x t
  refine ⟨fun A ↦ hf (pick k C x A),?_⟩
  intro c j X
  have hh (A : Idx) : pick k C x A ∈ C x := by
    unfold pick
    split
    · assumption
    exact (hl x).1
  let H := matrix k F (C x) c j X
  exact (Nat.add_le_add_right (H.rank_submatrix_le (fun A ↦ ⟨_,hh A⟩) (id : Ks → Ks)) 1).trans
    ((hl x).2 c j X)

noncomputable def hits (C : cover) (y : Y) :=
  Finset.univ.filter fun A : Idx ↦ y ∈ C (y - corr A)

def Covered (Q : ℕ) (C : cover) (y : Y) :=
  Fintype.card Idx ≤ Q * (hits k C y).card

theorem enough (Q : ℕ) (F : offer) (C : cover) (b : Y) (s : Ks)
    (h : Covered k Q C (b+sig s)) :
    Enough k Q F plus (fill k F C) b s 0 := by
  refine ⟨_,h,fun A hA ↦ ⟨1,by simp,fun X ↦ ?_⟩⟩
  have hh := (Finset.mem_filter.mp hA).2
  simp only [NeighborPanels.lookup,fill,SparseSigns.positive,← add_sub_assoc,← sub_eq_add_neg,
    pick,sub_add_cancel,hh,ite_true,one_mul,sub_self,abs_zero,le_refl]

noncomputable def loss (Q : ℕ) (C : cover) :=
  𝔼 y, if Covered k Q C y then (0:ℝ) else 1

theorem change (Q : ℕ) (C : cover) :
    (𝔼 b, 𝔼 s : Ks, if Covered k Q C (b+sig s) then (0:ℝ) else 1) = loss k Q C := by
  rw [Finset.expect_comm]
  symm
  rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty (loss k Q C)]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  symm
  exact Fintype.expect_equiv (Equiv.addRight (sig s)) _ _ fun _ ↦ rfl

end

/-! ## Negligible failure of a response cover -/

section

theorem secure (hl : OuterLWE.Secure FreeSet.index aux) (P Q : Polynomial ℕ)
    (F : Observers) (hf : ∀ᶠ i in atTop, OnMasks i (F i) (P.eval i))
    (C : ∀ i, Affine.Body i → Finset (Affine.Body i))
    (hc : ∀ᶠ i in atTop, Local i (F i) (C i))
    (hn : negligible (fun i ↦ ENNReal.ofReal (loss i (Q.eval i) (C i)))) :
    DigitSlice.Secure noise F := by
  let r (i : ℕ) (b : Affine.Body i) (s : Bits (dimension i)) :=
    if Covered i (Q.eval i) (C i) (b + StoredParity.signal (native i) (publicSamples i) s)
      then (0:ℝ) else 1
  refine NeighborPanels.partial_rows hl P P Q F hf (fun _ _ _ _ ↦ true)
    (fun i ↦ fill i (F i) (C i)) ?_ r ?_ ?_ ?_
  · filter_upwards [hf,hc] with i hi hh
    exact ready i P _ hi hh
  · refine Eventually.of_forall fun i b s ↦ ?_
    unfold r
    split <;> norm_num
  · refine Eventually.of_forall fun i b s ↦ ?_
    unfold r
    split
    · exact Or.inl (enough i _ _ _ _ _ (by assumption))
    exact Or.inr le_rfl
  simpa only [r,change] using hn

end

end FormalProof4FHE.LWE.GSWOneCircular.ResponseCovers
