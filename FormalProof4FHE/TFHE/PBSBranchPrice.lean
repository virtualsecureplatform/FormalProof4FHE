module
public import FormalProof4FHE.TFHE.PBSBranchCost
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Branch
open Double Triple.Dormant Fiber Slide

set_option exponentiation.threshold 8192
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

def units50 (m : ℕ) :=
  if m ≤ 2491 then 1 else 1 + 3*2^(m-2493)

theorem convert_cost (m : ℕ) : 3 * budget (max 1 m) ≤ (units50 m:ℝ)/2^50 := by
  rw [units50]
  split
  next hm =>
    refine (mul_le_mul_of_nonneg_left (budget_le (show max 1 m ≤ 2491 by omega))
      (by norm_num : (0:ℝ) ≤ 3)).trans ?_
    norm_num [budget]
  next hm =>
    have hp : 2^(max 1 m) ≤ (2:ℝ)^2493 * 2^(m-2493) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat]
    unfold budget
    linarith

theorem units_le (m : ℕ) (h : m ≤ 2501) : units50 m ≤ 769 := by
  rw [units50]
  split
  · decide
  have hp := Nat.pow_le_pow_right (show 0 < 2 by decide) (show m-2493 ≤ 8 by omega)
  omega

theorem missing_bound (os : List Op) (o : Op) (h : fits n os (ordered o)) :
    (stockLaw rows (n+1)).real {v | ¬ FourStep.verified bits t os o v} ≤
      (units50 os.length:ℝ)/2^50 :=
  (measureReal_mono fun v hv => needs bits t os o v hv).trans
    ((triple bits rows t os _ (FourStep.sorted o) h).trans (convert_cost _))

def priced (n d : ℕ) (f : Route.Score) :=
  ∀ (b : Fin (n+1) → Bool) (r : RowLaws stock) (t : Twiddles)
    (os : List Op) (o : Op), f os o < 4096 →
    (stockLaw r (n+1)).real {v | ¬ exceptional v.1 ∧ FourStep.miss d b t os o v} ≤
      (f os o:ℝ)/2^50

def directCost (n c : ℕ) : Route.Score := fun os o =>
  if fits n os (ordered o) then units50 os.length + c else 4096

theorem direct_ok {d c : ℕ} (hr : FourStep.Rate d c) : priced n d (directCost n c) := by
  intro b r t os o h
  rw [directCost] at h ⊢
  split at h
  next hf =>
    rw [ite_eq_left hf,Nat.cast_add,add_div]
    have hu := (measureReal_union_le _ _).trans
      (add_le_add (missing_bound b r t os o hf) (hr b r t os o))
    refine (measureReal_mono ?_).trans hu
    exact fun _ hv => or_iff_not_imp_left.mpr fun h => ⟨hv.1,hv.2,not_not.mp h⟩
  omega

end Circuit.Branch
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
