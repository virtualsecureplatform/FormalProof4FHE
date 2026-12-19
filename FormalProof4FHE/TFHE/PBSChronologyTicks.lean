module
public import FormalProof4FHE.TFHE.PBSChronologyJoint
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Chronology
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
def marginal (c g : ℕ) := 1 + c * 2^29 + if 220 ≤ g then 2^(g-220) else 0

theorem amount_succ (c g : ℕ) :
    amount c (g+1) = amount c g + marginal c g := by
  unfold amount marginal
  rw [Nat.succ_mul]
  split
  next h =>
    rw [show g+1-220 = g-220+1 by omega,pow_succ]
    omega
  next h =>
    rw [show g+1-220 = 0 by omega,show g-220 = 0 by omega]
    omega

theorem marginal_mono (c : ℕ) : Monotone (marginal c) := by
  intro i j hij
  unfold marginal
  apply Nat.add_le_add_left
  split
  next h =>
    rw [ite_eq_left (h.trans hij)]
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right hij _)
  exact Nat.zero_le _

theorem linear_bound (c q g : ℕ) (h₁ : amount c 1 ≤ q) (hg : 1 ≤ g)
    (h : marginal c g ≤ q) : amount c g ≤ g*q := by
  induction g with
  | zero => omega
  | succ g ih =>
    by_cases he : g = 0
    · simpa [he] using h₁
    have hh := (marginal_mono c (Nat.le_succ g)).trans h
    rw [amount_succ,Nat.succ_mul]
    exact Nat.add_le_add (ih (by omega) hh) hh

/-- It suffices to check the smallest and largest positive sizes.
The extra rank charge has nondecreasing forward differences. -/
theorem interval (c q k : ℕ) (h₁ : amount c 1 ≤ q) (hk : amount c k ≤ k*q)
    (g : ℕ) (hg : 1 ≤ g) (hl : g ≤ k) : amount c g ≤ g*q := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : g = k+1
    · exact he ▸ hk
    apply ih _ (by omega)
    by_cases h : marginal c k ≤ q
    · exact linear_bound c q k h₁ (by omega) h
    rw [amount_succ,Nat.succ_mul] at hk
    omega

theorem amount_mono (c : ℕ) : Monotone (amount c) :=
  monotone_nat_of_le_succ fun _ => by rw [amount_succ]; exact Nat.le_add_right _ _
end Circuit.Chronology
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
