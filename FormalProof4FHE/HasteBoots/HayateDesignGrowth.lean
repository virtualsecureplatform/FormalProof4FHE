module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic.Ring

@[expose] public section
/-! An elementary leading coefficient comparison for homogeneous polynomial spaces. -/
namespace FormalProof4FHE.HasteBoots.HayateDesign
open Finset Module MvPolynomial
open scoped Classical
noncomputable section



theorem homogeneous_rank {σ F : Type} [Field F] [Fintype σ] {m : ℕ}
    (card : Fintype.card σ = m+1) (n : ℕ) :
    finrank F (homogeneousSubmodule σ F n) = (n + m).choose m := by
  let s : Set (σ →₀ ℕ) := {d | d.degree = n}
  let e : Sym σ n ≃ ↥s := Sym.equivNatSum σ n
  let : Fintype ↥s := Fintype.ofEquiv _ e
  rw [homogeneousSubmodule_eq_finsupp_supported]
  change finrank F (restrictSupport F s) = _
  rw [finrank_eq_card_basis (basisRestrictSupport F s),← Fintype.card_congr e,
    Sym.card_sym_eq_choose,card,show m+1+n-1 = m+n by omega]
  rw [← Nat.choose_symm (show n ≤ m+n by omega),Nat.add_sub_cancel,Nat.add_comm]

theorem power_remainder (a b m : ℕ) :
    ∃ c, ∀ n : ℕ, 0 < n → (a*n+b)^m * n ≤ (a^m*n+c)*n^m := by
  induction m with
  | zero => exact ⟨0,fun n _ => by simp⟩
  | succ m ih =>
    obtain ⟨c,h⟩ := ih
    refine ⟨a^m*b+c*a+c*b,fun n pos => ?_⟩
    calc
      _ = ((a*n+b)^m*n)*(a*n+b) := by ring
      _ ≤ ((a^m*n+c)*n^m)*(a*n+b) := Nat.mul_le_mul_right _ (h n pos)
      _ = (a^(m+1)*n+(a^m*b+c*a))*n^(m+1)+c*b*n^m := by ring
      _ ≤ (a^(m+1)*n+(a^m*b+c*a))*n^(m+1)+c*b*n^(m+1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (Nat.le_succ _))) _
      _ = _ := by ring

theorem compare_growth {m d r : ℕ}
    (h : ∀ n, d * (n+m).choose m ≤ (r*(n+d)+m).choose m) :
    d ≤ r^m := by
  obtain ⟨c,hc⟩ := power_remainder r (r*d+m) m
  let n := c+1
  have pos : 0 < n := Nat.succ_pos _
  have bound : d*n^m ≤ (r*n+(r*d+m))^m := by
    calc
      _ ≤ d * (n+m).descFactorial m :=
        Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (show n ≤ n+m+1-m by omega) _).trans
          (Nat.pow_sub_le_descFactorial (n+m) m))
      _ = m.factorial * (d * (n+m).choose m) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose,mul_left_comm]
      _ ≤ m.factorial * (r*(n+d)+m).choose m := Nat.mul_le_mul_left _ (h _)
      _ ≤ _ := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose,mul_add,add_assoc]
        exact Nat.descFactorial_le_pow _ _
  have b := (Nat.mul_le_mul_right n bound).trans (hc n pos)
  rw [mul_right_comm] at b
  have l := Nat.le_of_mul_le_mul_right b (pow_pos pos _)
  by_contra! big
  have bad := Nat.mul_le_mul_right n (show r^m+1 ≤ d from big)
  rw [add_mul,one_mul] at bad
  omega

end
end FormalProof4FHE.HasteBoots.HayateDesign
