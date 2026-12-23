module
public import FormalProof4FHE.TFHE.PBSPriorityLinked
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Priority
open Double Triple.Dormant Fiber
open Margin (Quote usage)
open AngleCount (discount)
set_option exponentiation.threshold 8192
variable {n d k l m g a z : ℕ} {b : ℚ} (Q : Quote d)
variable (bits : Fin (n+1) → Bool) (laws : RowLaws stock) (t : Twiddles)

def stretch (u : ℚ) := u * ((867/1000) / 2^5453)
def early (k l : ℕ) : ℚ :=
  (l:ℚ)^2 * stretch (2^5516 * (3/4)^(2758-k)) / ((l-k:ℕ) * ((l-k:ℕ)-1:ℚ))
def lastSq (k m : ℕ) : ℚ := (140/41)^2 * stretch (2^(m-1) * (3/2)^(2758-k))

def fixed (k l m : ℕ) : ℚ :=
  1/2^896 + (1/2^630 + m * (1/2^79) +
    (1/2^80 + discount * (209/28 * (2^40 * (181/209)^(5516-(l-1)))) + early k l))

def enough (k l m : ℕ) (b : ℚ) : Bool :=
  let v := b - fixed k l m
  decide (k ≤ 2758 ∧ k+2 ≤ l ∧ l ≤ 5517 ∧ 0 ≤ v ∧ lastSq k m ≤ v^2)

theorem fixed_cast (k l m : ℕ) :
    (fixed k l m : ℝ) = 1/2^896 + (Precise.initial m + (AngleCount.reserve l + charge k l)) := by
  unfold fixed Precise.initial AngleCount.reserve Leaf.balance Parity.charge Folded.price
    early stretch charge expense width
  push_cast
  rfl

theorem last_cast (k m : ℕ) : (lastSq k m : ℝ) = budget k m ^ 2 := by
  rw [budget,mul_pow,toll_sq]
  unfold lastSq stretch expense spanSize
  push_cast
  rfl

theorem numeric (h : enough k l m b) (hg : g ≤ m) :
    1/2^896 + (Precise.initial g + (AngleCount.reserve l + charge k l + budget k g)) ≤ (b:ℝ) := by
  obtain ⟨_,_,_,ha,hb⟩ := of_decide_eq_true h
  have hd := Rat.cast_le (K := ℝ) |>.mpr hb
  rw [last_cast,Rat.cast_pow] at hd
  have he := le_of_sq_le_sq hd (Rat.cast_nonneg.mpr ha)
  rw [Rat.cast_sub] at he
  have hm : Precise.initial g ≤ Precise.initial m := add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hg) (by positivity))
  rw [← add_assoc (Precise.initial g) _ (budget k g),← add_assoc _ _ (budget k g),← fixed_cast]
  refine le_trans (add_le_add ?_ (budget_mono k hg)) (le_sub_iff_add_le'.mp he)
  rw [fixed_cast,fixed_cast]
  exact add_le_add le_rfl (add_le_add hm le_rfl)
end Circuit.Priority
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
