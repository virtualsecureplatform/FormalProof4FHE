module
public import FormalProof4FHE.TFHE.PBSBalancedProfile
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Balanced
open Double Triple.Dormant Fiber Exposure Expansion Expansion.Term
open Grouped (high low)
def book (K e l : ℕ) := (min K l : ℕ)*(1/(2:ℝ)^e) + Leaf.balance l

variable {k K b e m l d : ℕ}

theorem one (hl : 1 ≤ l) (hn : l+1 ≤ 5517) :
    book K e l + Folded.price l ≤ book K e (l+1) := by
  have hx := Leaf.pay_step l hn
  rw [ite_eq_right (show l ≠ 0 by omega)] at hx
  rw [book,book,add_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)) hx

theorem many (hl : d+l ≤ K) :
    book K e l + Padded.allowance e 0 d ≤ book K e (d+l) := by
  rw [book,book,min_eq_right (show l ≤ K by omega),min_eq_right hl,Padded.allowance,
    mul_zero,add_zero,Nat.cast_add]
  have hi := Leaf.monotone (show l ≤ d+l by omega)
  linarith only [hi]

theorem first (hl : l ≤ k) (hk : k ≤ K) : l*(1/(2:ℝ)^e) ≤ book K e l := by
  rw [book,min_eq_right (hl.trans hk)]
  exact le_add_of_nonneg_right (Parity.charge_nonneg _)

theorem last (hl : l ≤ d) : book K e l ≤ K*(1/(2:ℝ)^e) + Leaf.balance d :=
  add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) (by positivity))
    (Leaf.monotone hl)
end Circuit.Balanced
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
