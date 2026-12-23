import FormalProof4FHE.LWE.GSWOneCircularExtrapolate
import Mathlib.Data.Nat.Choose.Bounds

/-! # Binomial coefficients for uniform finite sampling without Pascal recursion -/

open OracleComp
open scoped FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.Extrapolate

variable {α : Type}

def draw {N : ℕ} [NeZero N] (T : Fin N → α → ProbComp Bool) (x : α) : ProbComp Bool := do
  let j ← $ᵗ Fin N
  T j x

namespace Binomial

def compute : ℕ → ℕ → ℕ × ℕ
  | _, 0 => (1, 1)
  | 0, _+1 => (0, 1)
  | n+1, j+1 =>
    let prev := compute n j
    ((n+1) * prev.1 / (j+1), prev.2 + 4)

def binom (n j : ℕ) := (compute n j).1

theorem correct (n j : ℕ) : binom n j = n.choose j := by
  induction n generalizing j with
  | zero => cases j <;> rfl
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j =>
      change (n+1) * binom n j / (j+1) = _
      rw [ih, Nat.add_one_mul_choose_eq, Nat.mul_div_cancel _ (Nat.succ_pos _)]

theorem compute_cost (n j : ℕ) : (compute n j).2 ≤ 4*n+1 := by
  induction n generalizing j with
  | zero => cases j <;> simp [compute]
  | succ n ih =>
    cases j with
    | zero => simp [compute]
    | succ j => simp only [compute]; have := ih j; omega

theorem width (n j : ℕ) : (n+1) * binom n j ≤ (n+1)*2^n := by
  rw [correct]
  exact Nat.mul_le_mul_left _ (Nat.choose_le_two_pow n j)

def sampleAt {α : Type} (n j : ℕ) (hj : j ≤ n) (T : Fin (n.choose j) → α → ProbComp Bool) :=
  let _ : NeZero (binom n j) := ⟨by rw [correct]; exact Nat.choose_ne_zero hj⟩
  draw fun k : Fin (binom n j) ↦ T (Fin.cast (correct n j) k)

theorem sampleAt_eq {α : Type} (n j : ℕ) (hj : j ≤ n) [NeZero (n.choose j)]
    (T : Fin (n.choose j) → α → ProbComp Bool) : sampleAt n j hj T = draw T := by
  have aux (m : ℕ) (h : m = n.choose j) [NeZero m] :
      draw (fun k : Fin m ↦ T (Fin.cast h k)) = draw T := by
    subst m
    rfl
  let _ : NeZero (binom n j) := ⟨by rw [correct]; exact Nat.choose_ne_zero hj⟩
  exact aux _ (correct n j)

end Binomial

end FormalProof4FHE.LWE.GSWOneCircular.Extrapolate
