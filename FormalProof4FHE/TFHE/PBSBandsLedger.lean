module
public import FormalProof4FHE.TFHE.PBSBandsLeaf
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Bands
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Grouped (high low)
def book (K e l : ℕ) := (min K l : ℕ)*(1/(2:ℝ)^e) + (AngleCount.discount:ℝ) * Leaf.balance l
variable {k K b e m l d : ℕ}

theorem one (hl : 1 ≤ l) (hn : l+1 ≤ 5517) :
    book K e l + (AngleCount.discount:ℝ)*Folded.price l ≤ book K e (l+1) := by
  have hx := Leaf.pay_step l hn
  rw [ite_eq_right (show l ≠ 0 by omega)] at hx
  rw [book,book,add_assoc,←mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity))
    (mul_le_mul_of_nonneg_left hx AngleCount.positive.le)

theorem many (hl : d+l ≤ K) :
    book K e l + d*(1/(2:ℝ)^e) ≤ book K e (d+l) := by
  rw [book,book,min_eq_right (show l ≤ K by omega),min_eq_right hl,Nat.cast_add,
    add_mul,add_comm (_+_)]
  exact (add_assoc _ _ _).symm.le.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Leaf.monotone (by omega)) AngleCount.positive.le))

theorem first (hl : l ≤ k) (hk : k ≤ K) : l*(1/(2:ℝ)^e) ≤ book K e l := by
  rw [book,min_eq_right (hl.trans hk)]
  exact le_add_of_nonneg_right (mul_nonneg AngleCount.positive.le (Parity.charge_nonneg _))

theorem last (hl : l ≤ d) : book K e l ≤ K*(1/(2:ℝ)^e) + (AngleCount.discount:ℝ)*Leaf.balance d :=
  add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) (by positivity))
    (mul_le_mul_of_nonneg_left (Leaf.monotone hl) AngleCount.positive.le)
end Circuit.Bands
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
