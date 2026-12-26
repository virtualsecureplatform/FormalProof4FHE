module
public import FormalProof4FHE.TFHE.PBSCollapseBound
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

omit [NeZero N] in
theorem follows (s : Key N) (x : Fin N) (j : ℕ) :
    s ((advance s)^[j] x) = half^[j] (s x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',advance,
      Equiv.apply_symm_apply,ih]

omit [NeZero N] in
theorem smaller (z : Fin N) (n : ℕ) :
    (half^[n] z).val = z.val / 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ,← Nat.div_div_eq_div_mul,←ih]
    rfl

theorem stationary (z : Fin N) (n : ℕ) :
    half^[n+1] z = z ↔ z = 0 := by
  rw [Fin.ext_iff,smaller,Fin.ext_iff,Fin.val_zero]
  constructor
  · intro h
    by_contra hn
    exact (Nat.div_lt_self (Nat.pos_of_ne_zero hn)
      (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : n+1 ≠ 0))).ne h
  intro h
  rw [h,Nat.zero_div]

/-- Every single state marginal is exactly uniform, even at and
after the time that every orbit has entered the exceptional set. -/
theorem marginal (x y : Fin N) (n : ℕ) :
    (𝔼 s : Key N, flag ((advance s)^[n+1] x = y)) = (1:ℝ)/N := by
  have he : (𝔼 z : Fin N, flag (half^[n+1] z = z)) = (1:ℝ)/Fintype.card (Fin N) := by
    simp only [stationary]
    exact atom 0
  refine Eq.trans ?_ ((flat (half^[n+1]) he x y).trans (by rw [Fintype.card_fin]))
  refine Finset.expect_congr rfl fun s _ => ?_
  simp only [← follows,s.injective.eq_iff]

theorem collision (x y : Fin N) (hy : x ≠ y) :
    (N - 1:ℝ) * (𝔼 s : Key N, flag (advance s x = advance s y)) ≤ 1 := by
  have h := pairs x y hy (fun z u => flag (half u = half z))
  simp only [flag_true (show True from trivial),Fintype.expect_const] at h
  have he := h.le.trans (Finset.expect_le Finset.univ_nonempty fun z _ => small (half z))
  rw [Fintype.card_fin] at he
  have hv (s : Key N) : flag (advance s x = advance s y) =
      flag (half (s y) = half (s x)) := by
    rw [advance,advance,s.symm.injective.eq_iff,eq_comm (a := half (s x))]
  simp only [hv]
  linarith only [he]
end Circuit.Collapse
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
