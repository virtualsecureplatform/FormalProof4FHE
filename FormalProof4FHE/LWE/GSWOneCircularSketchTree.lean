import FormalProof4FHE.LWE.GSWOneCircularSketchLinear

/-! # Adaptive access to additive observations of all GSW bodies -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Sketch
open GSWSampling GSWStoredSecurityView

/-- The entire mask matrix and the observer's coins can select the initial tree. -/
inductive Tree (I R : Type) : ℕ → Type where
  | leaf (answer : ProbComp Bool) : Tree I R 0
  | ask {d : ℕ} (query : I) (next : R → Tree I R d) : Tree I R (d+1)

namespace Tree

variable {I R C : Type} {d : ℕ} (f : I → R)

def run : {d : ℕ} → Tree I R d → ProbComp Bool
  | _, .leaf answer => answer
  | _, .ask i next => run (next (f i))

def path : {d : ℕ} → Tree I R d → Fin d → I
  | _, .leaf _ => Fin.elim0
  | _, .ask i next => Fin.cons i (path (next (f i)))

variable [DecidableEq I]

def replay : {d : ℕ} → Tree I R d → (Fin d → I) → (Fin d → R) → ProbComp Bool
  | _, .leaf answer, _, _ => answer
  | _, .ask i next, p, y =>
    if p 0 = i then replay (next (y 0)) (fun j ↦ p j.succ) (fun j ↦ y j.succ)
    else pure false

theorem replay_eq (T : Tree I R d) (p : Fin d → I) :
    replay T p (f ∘ p) = if p = path f T then run f T else pure false := by
  induction T with
  | leaf answer => rw [ite_eq_left (Subsingleton.elim _ _)]; rfl
  | @ask d i next ih =>
    have hp : p = path f (.ask i next) ↔
        p 0 = i ∧ (fun j : Fin d ↦ p j.succ) = path f (next (f i)) := by
      simp only [path, funext_iff, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    rw [replay, run, if_congr hp rfl rfl]
    by_cases h : p 0 = i
    · rw [ite_eq_left h, if_congr (and_iff_right h) rfl rfl, Function.comp_apply, h]
      exact ih (f i) _
    · simp [h]

variable [Fintype I]

theorem sum_replay (T : Tree I R d) :
    accept (run f T) = ∑ p : Fin d → I, accept (replay T p (f ∘ p)) := by
  rw [Finset.sum_eq_single (path f T)]
  · simp [replay_eq]
  · intro p _ h
    simp [replay_eq, h, accept]
  · simp

theorem random_replay [Fintype C] (coins : ProbComp C) (T : C → Tree I R d) :
    accept (coins >>= fun c ↦ run f (T c)) =
      ∑ p : Fin d → I, accept (coins >>= fun c ↦ replay (T c) p (f ∘ p)) := by
  simpa only [one_mul, score] using
    linear coins (fun c ↦ run f (T c)) (fun _ : Fin d → I ↦ (1:ℝ))
      (fun p c ↦ replay (T c) p (f ∘ p)) (fun c ↦ by simpa using sum_replay f (T c))

end Tree

variable {q n m d : ℕ} {I C : Type} {G : Type} [AddCommGroup G]

def collect (L : I → Vec q m →+ G) (p : Fin d → I) : Vec q m →+ (Fin d → G) where
  toFun b j := L (p j) b
  map_zero' := by ext; simp
  map_add' := by intro x y; ext; simp

variable [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ) (D : Observer g n p)
  (L : I → Vec q (errorCount g n p) →+ G)
  (coins : ProbComp C) (T : Mask q n (errorCount g n p) → C → Tree I G d)

def adaptive : Prop := ∀ A b,
  accept (D (storeTranscript g (A,b))) =
    accept (coins >>= fun c ↦ Tree.run (fun i ↦ L i b) (T A c))

theorem adaptive_bound [Fintype I] [Fintype G] [Fintype C] (χ : ProbComp (ZMod q))
    (h : adaptive g p D L coins T) :
    advantage g n p χ D ≤ (Fintype.card I : ℝ)^d *
      Real.sqrt ((Fintype.card G : ℝ)^d / (2:ℝ)^n) := by
  classical
  let K := fun (u : Fin d → I) A y ↦ coins >>= fun c ↦ Tree.replay (T A c) u y
  have he := signed_bound g p χ D (fun _ : Fin d → I ↦ (1:ℝ)) (collect L) K
    (fun A b ↦ (h A b).trans (by
      simp only [one_mul]
      exact Tree.random_replay (fun i ↦ L i b) coins (T A)))
  simpa using he

end FormalProof4FHE.LWE.GSWOneCircular.Sketch
