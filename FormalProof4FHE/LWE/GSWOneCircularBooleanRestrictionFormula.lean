import FormalProof4FHE.LWE.GSWOneCircularBooleanRestrictionSwitching

/-! # Random restrictions of fixed-depth Boolean formulas -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.BooleanRestriction
open Prediction

section

variable {n w t L : ℕ}
local notation "Fn" => Bits n → Bool
local notation "State" => Rho n L

variable {m u d : ℕ}

/-- An input access may read a constant or an arbitrary unary function
of one bit. -/
inductive Literal {n : ℕ} : (Bits n → Bool) → Prop
  | bit (i : Fin n) (a : Bool → Bool) : Literal (fun x ↦ a (x i))
  | const (b : Bool) : Literal (fun _ ↦ b)

def Wiring (θ : Bits u → Bits n) := ∀ i, Literal (fun x ↦ θ x i)

theorem Literal.map (a : Bool → Bool) {f : Fn} (h : Literal f) :
    Literal (fun x ↦ a (f x)) := by
  cases h with
  | bit i b => exact .bit i (a ∘ b)
  | const => exact .const _

theorem Literal.pull {θ : Bits u → Bits n} (h : Wiring θ) {f : Fn} (hf : Literal f) :
    Literal (f ∘ θ) := by
  cases hf with
  | bit i a => exact Literal.map a (h i)
  | const => exact .const _

theorem Wiring.comp {v : ℕ} {θ : Bits u → Bits n} {ψ : Bits v → Bits u}
    (h : Wiring θ) (g : Wiring ψ) : Wiring (θ ∘ ψ) :=
  fun i ↦ Literal.pull g (h i)

theorem run_wiring (ρ : State) : Wiring (run ρ) := by
  intro i
  cases he : ρ i with
  | none =>
    simpa only [run,he,id_eq] using (Literal.bit i id)
  | some a =>
    simpa only [run,he] using (Literal.const (n := n) a.1)

theorem Literal.short {f : Fn} (h : Literal f) : Short 2 f := by
  cases h with
  | const => exact .leaf _ _
  | bit i a =>
    convert Short.branch i (Short.leaf 0 (a true)) (Short.leaf 0 (a false)) using 1
    funext x
    cases x i <;> simp

theorem branch_literal {p f g : Fn} (hp : Literal p) (hf : Short t f) (hg : Short t g) :
    Short (t+1) (fun x ↦ if p x then f x else g x) := by
  cases hp with
  | const b => cases b <;> simp [hf.mono (Nat.le_succ t),hg.mono (Nat.le_succ t)]
  | bit i a =>
    let next := fun (v : Bool) ↦ if a v then f else g
    have hh (v : Bool) : Short t (next v) := by unfold next; split <;> assumption
    convert Short.branch i (hh true) (hh false) using 1
    funext x
    cases h : x i <;> simp [h,next,ite_apply]

theorem Short.pull {θ : Bits u → Bits n} (h : Wiring θ) {f : Fn} (hf : Short t f) :
    Short t (f ∘ θ) := by
  induction hf with
  | leaf => exact .leaf _ _
  | branch i _ _ hf hg => exact branch_literal (h i) hf hg

/-- A bound of d layers of AND and OR gates, each with at most m inputs.
Negations can be placed anywhere. Conjunction is derived by De Morgan. -/
inductive Formula {n : ℕ} (m : ℕ) : ℕ → (Bits n → Bool) → Prop
  | input {d : ℕ} {f : Bits n → Bool} (h : Literal f) : Formula m d f
  | neg {d : ℕ} {f : Bits n → Bool} (h : Formula m d f) :
      Formula m d (fun x ↦ !(f x))
  | any {d a : ℕ} (ha : a ≤ m) {f : Fin a → Bits n → Bool}
      (h : ∀ i, Formula m d (f i)) :
      Formula m (d+1) (fun x ↦ decide (∃ i, f i x = true))

theorem Formula.all {a : ℕ} (ha : a ≤ m) {f : Fin a → Fn}
    (h : ∀ i, Formula m d (f i)) :
    Formula m (d+1) (fun x ↦ decide (∀ i, f i x = true)) := by
  convert Formula.neg (Formula.any ha (fun i ↦ (h i).neg)) using 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp

theorem Formula.pull {θ : Bits u → Bits n} (h : Wiring θ) {f : Fn} (hf : Formula m d f) :
    Formula m d (f ∘ θ) := by
  induction hf with
  | input hl => exact .input (Literal.pull h hl)
  | neg _ ih => exact .neg ih
  | any ha _ ih => exact .any ha ih

abbrev Tape (n L d : ℕ) := Fin d → Rho n L

def cascade : {d : ℕ} → Tape n L d → Bits n → Bits n
  | 0, _ => id
  | _+1, ρ => cascade (Fin.tail ρ) ∘ run (ρ 0)

theorem cascade_wiring (ρ : Tape n L d) : Wiring (cascade ρ) := by
  induction d with
  | zero => exact fun i ↦ .bit i id
  | succ d ih => exact (ih (Fin.tail ρ)).comp (run_wiring (ρ 0))

theorem cascade_cons (ρ : Tape n L d) (a : State) :
    cascade (Fin.cons a ρ : Tape n L (d+1)) = cascade ρ ∘ run a := by
  simp [cascade]

theorem mean_cons (F : Tape n L (d+1) → ℝ) :
    (𝔼 ρ, F ρ) = 𝔼 τ : Tape n L d, 𝔼 a : State, F (Fin.cons a τ) := by
  let E := Fin.consEquiv (fun _ : Fin (d+1) ↦ Rho n L)
  have he := Fintype.expect_equiv E (fun p ↦ F (E p)) F (fun _ ↦ rfl)
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm] at he
  exact he.symm

end

/-! ## Iterating the switching bound through every Boolean layer -/

section

variable {n w t L : ℕ}
local notation "Fn" => Bits n → Bool
local notation "State" => Rho n L
variable {m d a : ℕ}
local notation "Tapes" => Tape n L d
local notation "small" => (1/2:ℝ)^t

noncomputable def miss (t : ℕ) (f : Fn) := if Short t f then (0:ℝ) else 1

theorem miss_bounds (t : ℕ) (f : Fn) : 0 ≤ miss t f ∧ miss t f ≤ 1 := by
  unfold miss
  split <;> norm_num

theorem miss_neg (t : ℕ) (f : Fn) : miss t (fun x ↦ !(f x)) ≤ miss t f := by
  by_cases h : Short t f
  · simp [miss,h,h.neg]
  · simpa only [miss,ite_eq_right h] using (miss_bounds t (fun x ↦ !(f x))).2

theorem gate_step (f : Fin a → Fn) (hl : 0 < L) (hw : 8 * t ≤ L) :
    (𝔼 ρ : State, miss t ((fun x ↦ decide (∃ j, f j x = true)) ∘ run ρ)) ≤
      small + ∑ j, miss t (f j) := by
  by_cases h : ∀ j, Short t (f j)
  · obtain ⟨T,ht,he⟩ := disjoin_trees f h
    rw [he]
    refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg fun _ _ ↦ (miss_bounds _ _).1)
    refine le_trans (Finset.expect_le_expect fun ρ _ ↦ ?_) (switch_mean hl hw t T ht)
    by_cases hh : Short t (disjunction T ∘ run ρ) <;> simp [bad,miss,hh]
  · push Not at h
    obtain ⟨j,hj⟩ := h
    have hu := Finset.single_le_sum (f := fun i ↦ miss t (f i))
      (fun _ _ ↦ (miss_bounds _ _).1) (Finset.mem_univ j)
    rw [show miss t (f j) = 1 by simp [miss,hj]] at hu
    refine le_add_of_nonneg_of_le (by positivity) ?_
    exact Finset.expect_le Finset.univ_nonempty fun _ _ ↦ (miss_bounds _ _).2.trans hu

theorem gate_average (f : Fin a → Fn) (hl : 0 < L) (hw : 8 * t ≤ L) :
    (𝔼 ρ : Tape n L (d+1), miss t ((fun x ↦ decide (∃ j, f j x = true)) ∘ cascade ρ)) ≤
      small + ∑ j, 𝔼 τ : Tapes, miss t (f j ∘ cascade τ) := by
  rw [mean_cons,← Finset.expect_sum_comm]
  refine le_trans (b := 𝔼 τ : Tapes, (small + ∑ j, miss t (f j ∘ cascade τ)))
    (Finset.expect_le_expect (fun τ _ ↦ ?_)) ?_
  · simp only [cascade_cons]
    exact gate_step (fun j ↦ f j ∘ cascade τ) hl hw
  · rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]

theorem layers (hl : 0 < L) (hw : 8 * t ≤ L) (ht : 2 ≤ t) {f : Fn}
    (h : Formula m d f) :
    (𝔼 ρ : Tapes, miss t (f ∘ cascade ρ)) ≤ ((m:ℝ)+1)^d * small := by
  induction h with
  | @input d f ha =>
    have he (ρ : Tape n L d) : Short t (f ∘ cascade ρ) :=
      ha.short.mono ht |>.pull (cascade_wiring ρ)
    simp only [miss,he,ite_true,Finset.expect_const Finset.univ_nonempty]
    positivity
  | neg _ ih =>
    exact (Finset.expect_le_expect fun _ _ ↦ miss_neg _ _).trans ih
  | @any d a ha f _ ih =>
    refine (gate_average (d := d) f hl hw).trans
      ((add_le_add (le_refl _) (Finset.sum_le_sum (fun i _ ↦ ih i))).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,pow_succ]
    have hb : (1:ℝ) ≤ (m+1:ℝ)^d := one_le_pow₀ (by simp)
    calc
      _ ≤ (m+1:ℝ)^d * small + m * ((m+1:ℝ)^d * small) :=
        add_le_add (le_mul_of_one_le_left (by positivity) hb)
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) (by positivity))
      _ = _ := by ring

end

end FormalProof4FHE.LWE.GSWOneCircular.BooleanRestriction
