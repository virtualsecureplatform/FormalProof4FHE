module
public import FormalProof4FHE.TFHE.PBSFringeTariff
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Fringe
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
def balance : ℕ → ℕ
  | 0 => 0
  | n+1 => balance n + tariff (n+1)

theorem accumulate (x d : ℕ) :
    balance x + d * tariff (x+d) ≤ balance (x+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc,balance,Nat.succ_mul,←Nat.add_assoc]
    exact Nat.add_le_add_right
      ((Nat.add_le_add_left (Nat.mul_le_mul_left d (declining (Nat.le_succ _))) _).trans ih) _

theorem monotone : Monotone balance := by
  intro x y h
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  exact (Nat.le_add_right _ _).trans (accumulate x d)

set_option maxRecDepth 10000 in
theorem ceiling : balance 2548 ≤ balance 1 + 68*512 := by
  decide +kernel
end Circuit.Fringe
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
