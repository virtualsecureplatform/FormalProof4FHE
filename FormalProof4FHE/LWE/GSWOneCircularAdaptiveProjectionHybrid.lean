import FormalProof4FHE.LWE.GSWOneCircularNativeRecordProbe

/-! # Individual projection comparisons for jointly chosen observers and translations -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.AdaptiveProjection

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

/-! ## Projecting the unmodified masks before estimating the adaptive decision -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Q" => ZMod (modulus k)
local notation "Cols" => Fin (count k)
local notation "obs" => HelperEntropy.Observation k
local notation "im" d:arg => BinaryAux.Image k d
local notation "mat" d:arg => Fin d → Bits (dimension k)

variable {S : Type} [Fintype S] [Nonempty S] (key : S → Bits (dimension k))
    (D : S → ViewObserver k) (z : S → HelperEntropy.Observation k)

def Model (d : ℕ) (β : ℝ) :=
  ∀ (C : mat d) (V : im d → Ks → obs),
    (𝔼 i, |probe (key i) (fun x ↦ test k (D i) (V (BinaryAux.code C (key i)) x + z i))|) ≤ β

variable {d : ℕ} {β ε : ℝ} (h : Model k key D z d β)
  (hc : ∀ i, SourceRank.Close k d (D i) ε)

omit [Nonempty S] in
include h in
theorem model (c : Cols) (j : ℕ) (a : obs) (y : Q) :
    (𝔼 i, |probe (key i) (fun x ↦
      compressed k d (D i) c j (key i) (z i+a) x y)|) ≤ β := by
  let g (X : Ks → obs) (i : S) :=
    probe (key i) (panel k (D i) c j (fun _ ↦ z i+a)
      (X (key i) + (0,Pi.single c y)) (key i))
  have he (i : S) : probe (key i) (fun x ↦
      compressed k d (D i) c j (key i) (z i+a) x y) =
      expectation (BinaryAux.draw k d) (fun X ↦ g X i) :=
    RowColumn.model k d (D i) c j (key i) (fun _ ↦ z i+a) y
  simp_rw [he]
  refine convex (BinaryAux.draw k d) g ?_
  intro X hX
  obtain ⟨C,V,hv⟩ := JointCompression.project k d X hX
  let F (v : im d) (x : Ks) := V v + (0,Pi.single c y) + a + RowColumn.change k c j x 0
  have ht (i : S) (x : Ks) :
      X (key i) + (0,Pi.single c y) + (z i + a) + RowColumn.change k c j x 0 =
        F (BinaryAux.code C (key i)) x + z i := by
    rw [hv]
    unfold F
    abel
  have hh (i : S) : g X i = probe (key i)
      (fun x ↦ test k (D i) (F (BinaryAux.code C (key i)) x + z i)) := by
    apply congrArg (probe (key i))
    funext x
    exact congrArg (test k (D i)) (ht i x)
  simp_rw [hh]
  exact h C F

include h hc in
theorem coefficient (c : Cols) (j : ℕ) (a : obs) (y : Q) :
    (𝔼 i, |probe (key i) (fun x ↦ branch k (D i) c j (key i) (z i+a) x y)|) ≤ ε+β := by
  refine le_trans ?_ (add_le_add le_rfl (model k key D z h c j a y))
  rw [← Finset.expect_const (ι := S) Finset.univ_nonempty ε,← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun i _ ↦ RowColumn.continuity k (key i) _ _
    (fun _ ↦ hc i (key i) _)

end

/-! ## Replacing all response columns with the same selected observer -/

section

variable (k : ℕ)
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Q" => ZMod (modulus k)
local notation "Cols" => Fin (count k)
local notation "obs" => HelperEntropy.Observation k

local notation "W" => width k

variable {S : Type} [Fintype S] [Nonempty S] (key : S → Bits (dimension k))
    (D : S → ViewObserver k) (z : S → HelperEntropy.Observation k)

variable {d : ℕ} {β ε : ℝ} (h : Model k key D z d β)
  (hc : ∀ i, SourceRank.Close k d (D i) ε)
include h hc

theorem digit (c : Cols) (j : ℕ) (o : obs) :
    (𝔼 x, |layer k j (rate k (D x) c (key x) (z x+o)) 0|) ≤
      (ε+β) + (ε+β) := by
  let G := fun (u : ℕ) (x : S) ↦
    probe (key x) (fun a ↦ avg k u (branch k (D x) c j (key x) (z x+o) a) 0)
  have hb (u : ℕ) : (𝔼 x, |G u x|) ≤ ε+β := by
    simp only [G,RowColumn.probe_avg]
    exact average (fun x (b : Q) ↦ probe (key x)
      (fun a ↦ branch k (D x) c j (key x) (z x+o) a (2^u*b)))
      (fun b ↦ coefficient k key D z h hc c j o (2^u*b))
  have he (x : S) : layer k j (rate k (D x) c (key x) (z x+o)) 0 =
      G (j+1) x - G j x := by
    rw [← RowColumn.exact_slice]
    exact NativeDiagonal.probe_linear (key x) _ _
  simp_rw [he]
  exact triangle _ _ (hb _) (hb _)

theorem column (c : Cols) :
    (𝔼 x, |atStep k (D x) (z x) (key x) c.val -
      atStep k (D x) (z x) (key x) (c.val+1)|) ≤
      W * ((ε+β) + (ε+β)) := by
  let Z (v : Y) (a : S) := z a + (0,before k c.val v)
  let F (v : Y) (x : S) := rate k (D x) c (key x) (Z v x)
  have he (x : S) : atStep k (D x) (z x) (key x) c.val -
      atStep k (D x) (z x) (key x) (c.val+1) =
        𝔼 v, ∑ j ∈ Finset.Ico 0 W, layer k j (F v x) 0 := by
    rw [FreshEntropy.next]
    simp_rw [← DigitSlice.telescope k (F _ x) 0 (Nat.zero_le W)]
    rw [Finset.expect_sub_distrib]
    simp only [F,Z,atStep,RowColumn.rate,Pi.single_zero,show (0,0) = (0:obs) from rfl,add_zero]
  simp_rw [he]
  refine average (fun x v ↦ ∑ j ∈ Finset.Ico 0 W, layer k j (F v x) 0) ?_
  intro v
  have ht := total (Finset.Ico 0 W) (fun x j ↦ layer k j (F v x) 0)
    (fun j _ ↦ digit k key D z h hc c j (0,before k c.val v))
  rw [Nat.card_Ico,Nat.sub_zero] at ht
  exact ht

theorem translated_bound :
    (𝔼 x, FreshLabels.deviation k (D x) (z x) (key x)) ≤
      FreshEntropy.loss k * (ε+β) := by
  let a := (W:ℝ) * ((ε+β) + (ε+β))
  let f (x : S) := atStep k (D x) (z x) (key x)
  have ht : ∀ j ≤ count k, (𝔼 x, |f x 0 - f x j|) ≤ (j:ℝ) * a := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      refine le_trans ?_ (add_le_add (ih (Nat.le_of_succ_le hj))
        (column k key D z h hc ⟨j,hj⟩))
      rw [← Finset.expect_add_distrib]
      exact Finset.expect_le_expect fun x _ ↦ abs_sub_le _ (f x j) _
  have hs := ht _ le_rfl
  simp only [f,FreshEntropy.begin_eq,FreshEntropy.end_eq] at hs
  refine hs.trans (le_of_eq ?_)
  unfold a FreshEntropy.loss
  ring

end

end FormalProof4FHE.LWE.GSWOneCircular.AdaptiveProjection
