import FormalProof4FHE.LWE.GSWOneCircularCornerRestore

/-! # One randomized test to set a list of pivots exactly -/

open OracleComp
open scoped FormalProof4FHE BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Corner
open Orbit Extrapolate

variable {q d : ℕ} [NeZero q] {α : Type} (L U : ProbComp α)
  (K : Table q d → α → ProbComp Bool)

def chooseRow (next : (Word → ZMod q) → α → ProbComp Bool) (a : ZMod q) :=
  Color.mix fun b : Bool ↦
    if b then next (row a a)
    else signed 0 (Color.mix fun r ↦ next (row a r)) (Color.mix fun r ↦ next (row (other a) r))

theorem choose_delta (next : (Word → ZMod q) → α → ProbComp Bool) (a : ZMod q) :
    4 * delta L U (chooseRow next a) =
      2 * delta L U (next (row a a)) +
      (𝔼 r, delta L U (next (row a r))) - (𝔼 r, delta L U (next (row (other a) r))) := by
  rw [chooseRow, Color.mix_delta, Fintype.expect_eq_sum_div_card]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, Fintype.card_bool,
    Nat.cast_ofNat, delta_signed, pow_zero, Color.mix_delta]
  ring

def compileRows : List (Triangle.Index d) → Table q d → α → ProbComp Bool
  | [], T => K T
  | i :: I, T => chooseRow (fun R ↦ compileRows I (Function.update T i R)) (T i (false,false))

def Ready (I : List (Triangle.Index d)) (T : Table q d) :=
  (∀ i ∈ I, T i = fun _ ↦ T i (false,false)) ∧
  ∀ i ∉ I, T i (false,false) + T i (false,true) + T i (true,false) + T i (true,true) = 1

omit [NeZero q] in
theorem ready_tail {I : List (Triangle.Index d)} {i : Triangle.Index d} {T : Table q d}
    (h : Ready (i :: I) T) (hi : i ∉ I) (a r : ZMod q) :
    Ready I (Function.update T i (row a r)) := by
  constructor
  · intro j hj
    have hn : j ≠ i := fun he ↦ hi (he ▸ hj)
    rw [Function.update_of_ne hn]
    exact h.1 j (List.mem_cons_of_mem _ hj)
  intro j hj
  by_cases he : j = i
  · subst j; rw [Function.update_self]; exact ok a r
  rw [Function.update_of_ne he]
  exact h.2 j (by simp [he, hj])

theorem compile_eq (f : Pivots q d → ℝ)
    (hk : ∀ T, Valid T → delta L U (K T) = avg f T)
    (I : List (Triangle.Index d)) (hn : I.Nodup) (T : Table q d) (ht : Ready I T) :
    2^I.length * delta L U (compileRows K I T) = avg f T := by
  induction I generalizing T with
  | nil => simpa [compileRows] using hk T (fun i ↦ ht.2 i (by simp))
  | cons i I ih =>
    obtain ⟨hi,hd⟩ := List.nodup_cons.mp hn
    have hh (a r : ZMod q) := ih hd _ (ready_tail ht hi a r)
    let N := fun R ↦ compileRows K I (Function.update T i R)
    let a := T i (false,false)
    have he := congrArg (fun x : ℝ ↦ 2^I.length * x) (choose_delta L U N a)
    dsimp only [N] at he
    rw [mul_sub, mul_add, mul_left_comm _ (2:ℝ), Finset.mul_expect, Finset.mul_expect] at he
    simp_rw [hh] at he
    have hs := step f T i a (ht.1 _ (by simp))
    rw [← hs] at he
    rw [List.length_cons, pow_succ, compileRows]
    unfold a at he
    linarith only [he]

end FormalProof4FHE.LWE.GSWOneCircular.Corner
