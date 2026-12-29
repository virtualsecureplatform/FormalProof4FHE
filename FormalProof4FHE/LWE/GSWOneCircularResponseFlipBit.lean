import FormalProof4FHE.LWE.GSWOneCircularSumVotesSecurity

/-! # Selecting an actual response bit flip after seeing the complete short table -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ResponseFlip
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open ColumnSum (Swing)

open SumVotes (Valid Dominated)

/-! ## Selecting one response change from a finite set after observing the table -/

section

variable (k : ℕ)
local notation "Tr" => IntervalTriangle.Table k
local notation "Tag" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "src" => IntervalTriangle.source k

def translate (X : Tr) (y : Tag) := X + (0,y)

def law {α : Type} (pick : Tr → ProbComp α) (change : Tr → α → Tr) : ProbComp Tr := do
  let X ← src
  let i ← pick X
  pure (change X i)

theorem menu {α β : Type} [Fintype α] [Fintype β] [Nonempty β]
    (pick : Tr → ProbComp α) (change : Tr → α → Tr) (Y : β → Tag)
    (hy : ∀ j, Valid k (Y j))
    (h : ∀ X i, ∃ j, change X i = translate k X (Y j))
    {C : ℝ} (hc : (Fintype.card β:ℝ) ≤ C) :
    Dominated k (law k pick change) C := by
  intro f hf
  let A := fun j X ↦ f (translate k X (Y j))
  have hb (X : Tr) (i : α) : f (change X i) ≤ ∑ j, A j X := by
    obtain ⟨j,hj⟩ := h X i
    rw [hj]
    exact Finset.single_le_sum (f := fun r ↦ A r X) (fun _ _ ↦ hf _) (Finset.mem_univ j)
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (fun i ↦ expectation src (A i)) Finset.univ_nonempty
  refine ⟨Y j,hy j,?_⟩
  simp only [law,Span.bind_E,expectation_pure]
  calc
    _ ≤ expectation src (fun X ↦ ∑ i, A i X) := by
      apply Span.mono_E
      intro X
      exact (Span.mono_E (pick X) (hb X)).trans_eq (expectation_const _ _)
    _ = ∑ i, expectation src (A i) := Span.sum_E _ A
    _ ≤ ∑ _ : β, expectation src (A j) :=
      Finset.sum_le_sum fun i hi ↦ hj i hi
    _ = (Fintype.card β:ℝ) * expectation src (A j) := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ ≤ C * expectation src (A j) := by
      apply mul_le_mul_of_nonneg_right hc
      exact (expectation_const src (0:ℝ)).symm.le.trans
        (Span.mono_E _ (fun _ ↦ hf _))

end

/-! ## A literal bit flip without carries at a selected response -/

section

variable (k : ℕ)
local notation "J" => FreeSet.index k
local notation "w" => width (FreeSet.index k)
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k)/3
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "H" => (2 : ZMod (modulus (FreeSet.index k)))^(width (FreeSet.index k) -
  width (FreeSet.index k)/3)
local notation "Tr" => IntervalTriangle.Table k
local notation "m" => width (FreeSet.index k)/3
local notation "V" => (2:ZMod (modulus (FreeSet.index k)))^(width (FreeSet.index k)/3)
local notation "Tag" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "bitAt" => width (FreeSet.index k) - width (FreeSet.index k)/3 - width (FreeSet.index k)/3
local notation "U" => (2:ZMod (modulus (FreeSet.index k)))^(width (FreeSet.index k) -
  width (FreeSet.index k)/3 - width (FreeSet.index k)/3)

def flip (X : Tr) (c : Col) : Tr :=
  (X.1,Function.update X.2 c (MaskPrecision.flip bitAt (X.2 c)))

def shifts (j : Col × Bool) : Tag :=
  Pi.single j.1 (if j.2 then -U else U)

theorem mask (X : Tr) (c : Col) : (flip k X c).1 = X.1 := rfl

theorem digit (hh : bitAt < w) (X : Tr) (c j : Col) (i : ℕ) :
    ((flip k X c).2 j).val.testBit i =
      ((X.2 j).val.testBit i ^^ decide (j=c ∧ bitAt=i)) := by
  have hq : modulus J = 2^w := by unfold modulus; rfl
  by_cases he : j = c
  · subst j
    simp [flip,MaskPrecision.flip_bit hq hh]
  simp [flip,he]

theorem valid (j : Col × Bool) : Valid k (shifts k j) := by
  have hx : V * U = H := by
    rw [← pow_add,Nat.add_sub_of_le (show m ≤ b by omega)]
  have ht : ColumnSum.total (shifts k j) = if j.2 then -U else U := by
    simp [ColumnSum.total,shifts,Pi.single_apply]
  unfold Valid Swing
  rw [ht]
  split
  · right
    rw [mul_neg,hx]
  exact Or.inl hx

theorem word (hh : bitAt < w) (x : R) :
    MaskPrecision.flip bitAt x = x + (if x.val.testBit bitAt then -U else U) := by
  have hq : modulus J = 2^w := by unfold modulus; rfl
  split
  · rename_i hx
    have ht : (MaskPrecision.flip bitAt x).val.testBit bitAt = false := by
      simp [MaskPrecision.flip_bit hq hh,hx]
    have hs := MaskPrecision.flip_add ht
    rw [MaskPrecision.flip_inv hq hh] at hs
    exact (eq_sub_iff_add_eq.mpr hs.symm).trans (sub_eq_add_neg _ _)
  · exact MaskPrecision.flip_add (Bool.eq_false_iff.mpr ‹_›)

theorem represent (hh : bitAt < w) (X : Tr) (c : Col) :
    flip k X c = translate k X (shifts k (c,(X.2 c).val.testBit bitAt)) := by
  refine Prod.ext (by simp [flip,translate]) ?_
  funext j
  by_cases h : j = c
  · subst j
    simpa [flip,translate,shifts] using word k hh (X.2 c)
  simp [flip,translate,shifts,h,Pi.single_eq_of_ne]

end

end FormalProof4FHE.LWE.GSWOneCircular.ResponseFlip
