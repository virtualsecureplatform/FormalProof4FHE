import FormalProof4FHE.LWE.GSWOneCircularBlockRecordsChoice

/-! # Using all but one block of response positions -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.BlockRecords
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
open NativeSketch (centered)
open NativeTag (OnMasks)
open NativeHints (record)
open HintRank (dimensionOf)
open BlockDiagonal (masks table)
open ResponseCovers (Agrees)
open PairPacking (Meets)

/-! ## Using the reference words touching a response-dependent set -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "Y" => Affine.Body k
local notation "Rows" => Finset (Fin (dimension k))
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "part" T:arg t:arg => IntervalBits.high k T (width (FreeSet.index k)) t
local notation "Pick" => Affine.Body k → Finset (Fin (dimension k))

def live (T : Rows) (s : Ks) := T.filter fun i ↦ s i = true

theorem high_eq (T : Rows) (s : Ks) :
    part T s = ActiveProducts.correction k (live k T s) := by
  funext c
  unfold ActiveProducts.correction IntervalBits.high
  cases h : NativeHints.address k c with
  | none => rfl
  | some a =>
    rcases a with ⟨i,j,l⟩
    apply if_congr _ rfl rfl
    simp only [IntervalBits.Live,live,Finset.mem_filter,and_true]
    tauto

theorem agrees (V : Rows) (y : Y) (s : Ks) :
    Agrees k V (y + part (Vᶜ) s) y := by
  rw [high_eq]
  refine ⟨PairMarkers.identical k _ _,fun i j h ↦ ?_⟩
  have hh : ¬ Meets (live k Vᶜ s) (i,j) := by
    intro e
    have hi := (Finset.mem_filter.mp e.1).1
    have hj := (Finset.mem_filter.mp e.2.1).1
    exact h.elim (Finset.mem_compl.mp hi) (Finset.mem_compl.mp hj)
  rw [Pi.add_apply,PairMarkers.reference,ite_eq_right hh,add_zero]

/-- The rank condition concerns all displays compatible with one record.
Both requirements may fail at exceptional bases. -/
def Covers (r : ℕ) (F : offer) (B : Pick) (b : Y) :=
  (∀ x, Agrees k (B b) x b → B x = B b) ∧
    ∃ v : Fin r → Mask → ℝ, ∀ x, Agrees k (B b) x b →
      centered k F x ∈ Submodule.span ℝ (Set.range v)

theorem rank {r : ℕ} {F : offer} {B : Pick} {b : Y} (h : Covers k r F B b) :
    dimensionOf (table k F (B b)ᶜ b) ≤ r := by
  obtain ⟨v,hv⟩ := h.2
  refine (BlockDiagonal.rank k F (B b)ᶜ b).trans ?_
  simpa only [Fintype.card_fin] using HintRank.expanded (masks k F (B b)ᶜ b) v
    (fun t ↦ hv _ (agrees k (B b) b t))

def Stable (F : offer) (B : Pick) (b : Y) :=
  ∀ x, Agrees k (B b) x b → B x = B b ∧ centered k F x = centered k F b

theorem one {F : offer} {B : Pick} {b : Y} (h : Stable k F B b) :
    Covers k 1 F B b := by
  refine ⟨fun x hx ↦ (h x hx).1,fun _ ↦ centered k F b,fun x hx ↦ ?_⟩
  exact Submodule.subset_span ⟨0,(h x hx).2.symm⟩

noncomputable def rare (D r : ℕ) (F : offer) (B : Pick) :=
  𝔼 b, if (B b).card + D ≤ N ∧ Covers k r F B b then (0:ℝ) else 1

theorem penalty (D r : ℕ) (F : offer) (B : Pick) :
    failure k D r F (fun b ↦ (B b)ᶜ) ≤ rare k D r F B := by
  refine Finset.expect_le_expect fun b _ ↦ Finset.expect_le Finset.univ_nonempty fun s _ ↦ ?_
  split
  · split <;> norm_num
  rename_i hh
  rw [ite_eq_right (fun h ↦ hh ?_)]
  refine ⟨⟨?_,rank k h.2⟩,congrArg (fun V : Rows ↦ Vᶜ) (h.2.1 _ (agrees k (B b) b s))⟩
  rw [Finset.card_compl,Fintype.card_fin]
  omega

end

/-! ## A response record can leave only one small block unused -/

section

theorem selected {D : ℕ → ℕ} (hd : ∀ᶠ i in atTop, D i ≤ dimension i)
    (hp : IntervalDepth.Priced D)
    (P Q : Polynomial ℕ) (F : Observers)
    (hf : ∀ᶠ i in atTop, OnMasks i (F i) (P.eval i))
    (p : ∀ i, Affine.Body i → Finset (Fin (dimension i)))
    (hn : negligible (fun i ↦ ENNReal.ofReal (failure i (D i) (Q.eval i) (F i) (p i)))) :
    DigitSlice.Secure noise F := by
  refine BlockDiagonal.priced hd hp P (1+Q) F hf
    (fun i ↦ charge i (D i) (Q.eval i) (F i) (p i))
    (Eventually.of_forall fun i ↦ valid i _ _ _ _) ?_ (negligible_of_eventuallyLE ?_ hn)
  · refine Eventually.of_forall fun i ↦ ?_
    rw [Polynomial.eval_add,Polynomial.eval_one]
    exact paid i _ _ _ _
  exact Eventually.of_forall fun i ↦ ENNReal.ofReal_le_ofReal (missing_le i _ _ _ _)

theorem by_span {D : ℕ → ℕ} (hd : ∀ᶠ i in atTop, D i ≤ dimension i)
    (hp : IntervalDepth.Priced D)
    (P Q : Polynomial ℕ) (F : Observers)
    (hf : ∀ᶠ i in atTop, OnMasks i (F i) (P.eval i))
    (B : ∀ i, Affine.Body i → Finset (Fin (dimension i)))
    (hn : negligible (fun i ↦ ENNReal.ofReal (rare i (D i) (Q.eval i) (F i) (B i)))) :
    DigitSlice.Secure noise F := by
  refine selected hd hp P Q F hf (fun i b ↦ (B i b)ᶜ) (negligible_of_eventuallyLE ?_ hn)
  exact Eventually.of_forall fun i ↦ ENNReal.ofReal_le_ofReal (penalty i _ _ _ _)

theorem secure (hl : OuterLWE.Secure FreeSet.index aux)
    (P Q : Polynomial ℕ) (F : Observers)
    (hf : ∀ᶠ i in atTop, OnMasks i (F i) (P.eval i))
    (B : ∀ i, Affine.Body i → Finset (Fin (dimension i)))
    (hn : negligible (fun i ↦ ENNReal.ofReal (rare i (aux i) (Q.eval i) (F i) (B i)))) :
    DigitSlice.Secure noise F :=
  by_span (Eventually.of_forall IntervalTriangle.room) (OuterBlock.regular hl) P Q F hf B hn

theorem stable (hl : OuterLWE.Secure FreeSet.index aux)
    (P : Polynomial ℕ) (F : Observers)
    (hf : ∀ᶠ i in atTop, OnMasks i (F i) (P.eval i))
    (B : ∀ i, Affine.Body i → Finset (Fin (dimension i)))
    (hn : negligible (fun i ↦ ENNReal.ofReal (𝔼 b, if (B i b).card + aux i ≤ dimension i ∧
      Stable i (F i) (B i) b then (0:ℝ) else 1))) :
    DigitSlice.Secure noise F := by
  refine secure hl P 1 F hf B (negligible_of_eventuallyLE ?_ hn)
  refine Eventually.of_forall fun i ↦ ENNReal.ofReal_le_ofReal ?_
  rw [Polynomial.eval_one]
  refine Finset.expect_le_expect fun b _ ↦ ?_
  split
  · split <;> norm_num
  rename_i hh
  rw [ite_eq_right (fun h ↦ hh ⟨h.1,one i h.2⟩)]

end

end FormalProof4FHE.LWE.GSWOneCircular.BlockRecords
