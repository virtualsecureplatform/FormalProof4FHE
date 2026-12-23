module
public import FormalProof4FHE.TFHE.PBSCollapsePaths
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Collapse
open Triple.Dormant
variable {N : ℕ} [NeZero N]

theorem reach (s : Key N) (x : Fin N) (n : ℕ) :
    Backward.reach advance event anyState (n+1) s x ↔ (s x).val < 2^n := by
  induction n generalizing x with
  | zero =>
    simp only [Backward.reach,and_false,or_false,event,Fin.ext_iff,Fin.val_zero,pow_zero]
    omega
  | succ n ih =>
    rw [Backward.reach,ih (advance s x),advance,Equiv.apply_symm_apply,pow_succ]
    change s x = 0 ∨ True ∧ (s x).val/2 < 2^n ↔ _
    rw [Fin.ext_iff,Fin.val_zero,true_and,Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
    have h : 0 < 2^n := by positivity
    omega

theorem window (x : Fin N) (n : ℕ) :
    (𝔼 s : Key N, flag (Backward.reach advance event anyState (n+1) s x)) ≤
      (2:ℝ)^n / N := by
  simp only [reach]
  rw [image x (fun z => flag (z.val < 2^n)),Fintype.expect_eq_sum_div_card,Fintype.card_fin]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he := image_le (fun z : Fin N => z.val < 2^n) (fun z => z.val) (n := 2^n)
    (fun _ h => h) (fun _ _ _ _ he => Fin.ext he)
  push_cast at he
  exact he

theorem certain (s : Key N) (x : Fin N) (n : ℕ) (hn : N ≤ 2^n) :
    event s ((advance s)^[n] x) := by
  rw [event,follows,Fin.ext_iff,smaller,Fin.val_zero]
  exact Nat.div_eq_of_lt ((s x).isLt.trans_le hn)
end Circuit.Collapse
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
