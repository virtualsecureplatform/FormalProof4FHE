import FormalProof4FHE.LWE.GSWOneCircularSparseReadsCounting

/-! # Two logarithmic factors in the read bounds under binary LWE -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.SparseReads
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix
  (atRoot)
open PrecisionTrace (Follows marks Total)
open PrecisionGates (Positions heavy twoWidths twoWidths_fits at_root)
open PrecisionBudget (span quota)
open SparseSelect (Restores allowance)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (grows)
open DigitSchedule (Cheap)
open DigitSlice (Observers Secure)
open Finset

/-! ## At most four times the larger of the LWE dimension and the index -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Graph" => Finset (Triangle.Index (dimension k))
local notation "κ" => k+1
local notation "L" => (span k + 1)

theorem square_log (a : ℕ) (ha : 6 ≤ a) : (a+1)^2 ≤ 2^a := by
  induction a,ha using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    rw [pow_succ 2]
    nlinarith

theorem allowance_le (a : ℕ) (hk : 2^(a+6) ≤ κ) : allowance a k ≤ κ := by
  have hh : a+6 ≤ span k := Nat.le_log_of_pow_le (by decide) hk
  refine (show allowance a k ≤ L^2 from ?_).trans
    ((square_log _ (by omega)).trans (Nat.pow_log_le_self 2 (by omega)))
  rw [sq]
  exact Nat.mul_le_mul_right _ (by unfold span at hh ⊢; omega)

open Switch.Slice.Partial.Graph.Owners.Combined.Active (size_eq)
local notation "D" d:arg a:arg => SparseCover.size d (allowance a k)

theorem scale (d a : ℕ) (hk : 2^(a+6) ≤ κ) : D d a ≤ 4 * max d κ := by
  have ht := allowance_le k a hk
  have hp := SparseSelect.allowance_pos k a
  have hm : D d a ≤ SparseCover.size (max d κ) (allowance a k) := by
    unfold SparseCover.size
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.div_le_div_right (le_max_left _ _)) _)
  exact hm.trans (SparseCover.size_max (ht.trans (le_max_right _ _)))

theorem cover_fits (d a : ℕ) (hd : d ≤ dimension (atRoot k)) (hk : 2^(a+6) ≤ κ) :
    D d a ≤ N := by
  have hl : 64 ≤ κ := (show 2^6 ≤ 2^(a+6) from Nat.pow_le_pow_right
    (by decide) (by omega)).trans hk
  apply (scale k d a hk).trans
  have he : 4 * max d κ = max (4*d) (4*κ) := by
    rcases le_total d κ with h|h
    · rw [max_eq_right h,max_eq_right (Nat.mul_le_mul_left 4 h)]
    rw [max_eq_left h,max_eq_left (Nat.mul_le_mul_left 4 h)]
  rw [he,size_eq]
  apply max_le
  · apply (Nat.mul_le_mul_left 4 hd).trans
    rw [size_eq]
    have hs := at_root k (by omega)
    have hh : (atRoot k+1)^5 ≤ (9*κ)^3 := by
      refine le_trans (Nat.pow_le_pow_right (by omega) (by decide : 5 ≤ 6)) ?_
      rw [show 6 = 2*3 from rfl,pow_mul]
      exact Nat.pow_le_pow_left hs 3
    calc
      _ ≤ 4*(2*(9*κ)^3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh)
      _ = 2*(4*9^3*κ^3) := by ring
      _ ≤ 2*(κ^2*κ^3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        ((by decide : 4*9^3 ≤ 64^2).trans (Nat.pow_le_pow_left hl _)))
      _ = _ := by ring
  have hh := Nat.pow_le_pow_right (show 0 < κ by omega) (by decide : 2 ≤ 5)
  nlinarith

end

/-! ## Two logarithmic factors in the total cost -/

section

theorem threshold (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P J : Polynomial ℕ) (F : Observers) (c : ℕ)
    (h : ∀ᶠ i in atTop, ∃ r, r*(max (d (atRoot i)) (i+1))^2 ≤ c*(span i+1)^2*(i+1)^15 ∧
      Either i (P.eval i) (J.eval i) r (F i)) :
    Secure fresh F := by
  let a := 128*c
  refine SparseSelect.flagged d hd hl a P J
    (fun i ↦ PrecisionBudget.charge i + WordBudget.error i) ?_
    (negligible_ofReal_add PrecisionBudget.charge_small WordBudget.error_small) F ?_
  · apply Eventually.of_forall
    intro i
    refine add_nonneg ?_ (WordFlags.nonnegative i)
    unfold PrecisionBudget.charge NativeParity.bound NativeHalf.loss
    positivity
  filter_upwards [h,eventually_ge_atTop (2^18),eventually_ge_atTop (2^(a+6))]
    with i hi hk hki
  obtain ⟨r,hr,hf⟩ := hi
  have ht := hki.trans (Nat.le_succ _)
  refine ⟨cover_fits i _ a (hd _) ht,flagged i (hk.trans (Nat.le_succ _)) ?_ _ hf⟩
  have hm : a * (span i+1) ≤ allowance a i + 1 := by
    exact Nat.le_succ_of_le (Nat.mul_le_mul_right _ (Nat.le_succ a))
  calc
    _ ≤ 8*r*(4*max (d (atRoot i)) (i+1))^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (scale i _ a ht) _)
    _ = 128*(r*(max (d (atRoot i)) (i+1))^2) := by ring
    _ ≤ 128*(c*(span i+1)^2*(i+1)^15) := Nat.mul_le_mul_left _ hr
    _ = a*(span i+1)*(span i+1)*(i+1)^15 := by unfold a; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm)

end

/-! ## Concrete dimensions for the accepting-path bounds -/

section

def Rate (j : ℕ) (F : Observers) :=
  ∃ (P J : Polynomial ℕ) (t : ℕ), ∀ᶠ i in atTop, ∃ r, r ≤ t*(span i+1)^2*(i+1)^j ∧
    Either i (P.eval i) (J.eval i) r (F i)

theorem degree (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    {C a j : ℕ} (hC : ∀ᶠ i in atTop, d i ≤ C*(i+1)^a) (ha : 2 ≤ a) (hj : j+a = 15)
    (F : Observers) (h : Rate j F) : Secure fresh F := by
  obtain ⟨P,J,t,ht⟩ := h
  let c := C^2 * 9^a + 1
  apply threshold d hd hl P J F (t*c)
  filter_upwards [ht,grows.eventually hC,eventually_ge_atTop 9] with i hi hh hk
  obtain ⟨r,hr,hf⟩ := hi
  have hs : (max (d (atRoot i)) (i+1))^2 ≤ c*(i+1)^a := by
    rcases le_total (d (atRoot i)) (i+1) with hl' | hl'
    · rw [max_eq_right hl']
      exact (Nat.pow_le_pow_right (by omega) ha).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    rw [max_eq_left hl']
    calc
      _ ≤ (C*(atRoot i+1)^a)^2 := Nat.pow_le_pow_left hh _
      _ = C^2 * ((atRoot i+1)^2)^a := by
        rw [mul_pow,← pow_mul,← pow_mul,show a*2 = 2*a by omega]
      _ ≤ C^2*(9*(i+1))^a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (at_root i hk) _)
      _ = C^2*9^a*(i+1)^a := by rw [mul_pow,mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
  refine ⟨r,(Nat.mul_le_mul hr hs).trans ?_,hf⟩
  rw [← hj,pow_add]
  exact le_of_eq (by ring)

theorem native_degree (hl : Hard dimension) (F : Observers) (h : Rate 10 F) :
    Secure fresh F := by
  refine degree dimension (fun _ ↦ le_rfl) hl (C := 2) (a := 5) ?_ (by decide) rfl F h
  exact Eventually.of_forall fun i ↦
    (Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq i).le

theorem cubic_degree (hl : Hard cubic) (F : Observers) (h : Rate 12 F) :
    Secure fresh F := by
  refine degree cubic fits hl (C := 1) (a := 3) ?_ (by decide) rfl F h
  exact Eventually.of_forall fun i ↦ by simp [cubic]

theorem twoWidths_degree (hl : Hard twoWidths) (F : Observers) (h : Rate 13 F) :
    Secure fresh F := by
  refine degree twoWidths twoWidths_fits hl (C := 2) (a := 2) ?_ (by decide) rfl F h
  exact Eventually.of_forall fun _ ↦ le_rfl

end

end FormalProof4FHE.LWE.GSWOneCircular.SparseReads
