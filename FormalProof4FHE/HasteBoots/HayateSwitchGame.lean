module
public import FormalProof4FHE.HasteBoots.HayateSwitchPullback

@[expose] public section
/-! Finite interactive experiments. A certificate fixes the exceptional set before each fresh draw. Continuations may depend on every previous response. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

inductive Game : Type 1 where
  | finish (accept : Prop)
  | draw {X : Type} [Fintype X] [Nonempty X] (next : X → Game)

def Game.prob : Game → ℚ
  | .finish p => if p then 1 else 0
  | @Game.draw X _ _ k => (∑ x, (k x).prob) / Fintype.card X

inductive Bounded (D : ℕ) : ℕ → Game → Prop where
  | reject {p : Prop} {n : ℕ} (no : ¬p) : Bounded D n (.finish p)
  | step {n : ℕ} {X : Type} [Fintype X] [Nonempty X] {k : X → Game}
      (bad : Finset X) (small : bad.card * D ≤ Fintype.card X)
      (rest : ∀ x ∉ bad, Bounded D n (k x)) : Bounded D (n+1) (.draw k)

theorem Game.range (g : Game) : 0 ≤ g.prob ∧ g.prob ≤ 1 := by
  induction g with
  | finish p => rw [prob]; split <;> simp
  | @draw X _ _ k ih =>
    rw [prob]
    have pos : 0 < (Fintype.card X : ℚ) := by exact_mod_cast Fintype.card_pos
    refine ⟨div_nonneg (sum_nonneg fun x _ => (ih x).1) pos.le, (div_le_iff₀ pos).mpr ?_⟩
    simpa using (sum_le_sum (s := univ) fun x _ => (ih x).2)

theorem Bounded.sound {g : Game} {D n : ℕ} (h : Bounded D n g) :
    g.prob * D ≤ n := by
  induction h with
  | reject no => simp [Game.prob,no]
  | @step n X _ _ k bad small _ ih =>
    rw [Game.prob,div_mul_eq_mul_div,sum_mul]
    have pos : 0 < (Fintype.card X : ℚ) := by exact_mod_cast Fintype.card_pos
    apply (div_le_iff₀ pos).mpr
    have each (x : X) : (k x).prob * D ≤ (n:ℚ) + (if x ∈ bad then (D:ℚ) else 0) := by
      split
      · exact (mul_le_mul_of_nonneg_right (k x).range.2 (by positivity)).trans
          (by rw [one_mul]; exact le_add_of_nonneg_left (by positivity))
      · rename_i hx
        simpa using ih x hx
    refine (sum_le_sum fun x _ => each x).trans ?_
    rw [sum_add_distrib,sum_const,card_univ,← sum_filter,filter_mem_eq_inter,univ_inter,
      sum_const,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      mul_comm (n:ℚ)]
    exact add_le_add_right (by exact_mod_cast small) _

theorem step_when {D n : ℕ} {X : Type} [Fintype X] [Nonempty X] {k : X → Game}
    (P : X → Prop)
    (small : ∀ s : Finset X, (∀ x ∈ s, P x) → s.card * D ≤ Fintype.card X)
    (next : ∀ x, ¬P x → Bounded D n (k x)) : Bounded D (n+1) (.draw k) :=
  .step (univ.filter P) (small _ fun _ hx => (mem_filter.mp hx).2)
    fun x hx => next x (fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩))


end
end FormalProof4FHE.HasteBoots.HayateSwitch
