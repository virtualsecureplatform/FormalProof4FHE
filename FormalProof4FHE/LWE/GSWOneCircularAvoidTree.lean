import FormalProof4FHE.LWE.GSWOneCircularAvoid

/-! # Routing adaptive observations to one binary LWE challenge -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Avoid
open GSWSampling Restriction Extrapolate GSWStoredSecurityView GSWMixedStoredView
open Sketch (Tree)

variable {I G C : Type} {h N : ℕ}

theorem unchanged (T : Tree I G h) (f f' : I → G)
    (he : ∀ j, f (Tree.path f T j) = f' (Tree.path f T j)) :
    Tree.path f T = Tree.path f' T ∧ Tree.run f T = Tree.run f' T := by
  induction T with
  | leaf answer => exact ⟨rfl,rfl⟩
  | @ask h i next ih =>
    have hi : f i = f' i := he 0
    have ht := ih (f i) (fun j ↦ he j.succ)
    simp only [Tree.path, Tree.run, ← hi, ht.1, ht.2, and_self]

def keep (pick : (Fin h → I) → Option (Fin N)) (i : Option (Fin N))
    (T : Tree I G h) (f : I → G) : ProbComp Bool :=
  if pick (Tree.path f T) = i then Tree.run f T else pure false

theorem keep_eq (pick : (Fin h → I) → Option (Fin N)) (i : Option (Fin N))
    (T : Tree I G h) (f f' : I → G)
    (he : ∀ u, pick u = i → ∀ j, f (u j) = f' (u j)) :
    keep pick i T f = keep pick i T f' := by
  unfold keep
  by_cases h₁ : pick (Tree.path f T) = i
  · obtain ⟨a,b⟩ := unchanged T f f' (he _ h₁)
    rw [a,b]
  have h₂ : pick (Tree.path f' T) ≠ i := by
    intro h₂
    have ht := (unchanged T f' f (fun j ↦ (he _ h₂ j).symm)).1
    exact h₁ (ht ▸ h₂)
  simp [h₁,h₂]

variable {q n d l : ℕ} [NeZero q] [AddCommGroup G]
  (g : GSWGadget.Parameters q) (p : ℕ)
  (L : I → Sketch.Vec q (errorCount g n p) →+ G)
  (coins : ProbComp C) (T : Challenge g n p → C → Tree I G h)
  (pick : (Fin h → I) → Option (Fin N))

def observe : Observer g n p := fun v ↦
  let X := readView g (maskingView g v)
  coins >>= fun c ↦ Tree.run (fun j ↦ L j X.2) (T X.1 c)

def branch (i : Option (Fin N)) : Observer g n p := fun v ↦
  let X := readView g (maskingView g v)
  coins >>= fun c ↦ keep pick i (T X.1 c) (fun j ↦ L j X.2)

omit [NeZero q] in
theorem decompose [Fintype C] (v : StoredView g n p) :
    Sketch.accept (observe g p L coins T v) =
      Sketch.accept (branch g p L coins T pick none v) +
        ∑ i, Sketch.accept (branch g p L coins T pick (some i) v) := by
  let X := readView g (maskingView g v)
  let f := fun j ↦ L j X.2
  have hs := Sketch.linear coins (fun c ↦ Tree.run f (T X.1 c))
    (fun _ : Option (Fin N) ↦ (1:ℝ)) (fun i c ↦ keep pick i (T X.1 c) f)
  have he (c : C) : Sketch.accept (Tree.run f (T X.1 c)) =
      ∑ i : Option (Fin N), (1:ℝ) * Sketch.accept (keep pick i (T X.1 c) f) := by
    rw [Finset.sum_eq_single (pick (Tree.path f (T X.1 c)))]
    · simp [keep]
    · intro i _ hi
      simp [keep, Ne.symm hi, Sketch.accept]
    · simp
  have hu := hs he
  simp only [Fintype.sum_option, one_mul, Sketch.score] at hu
  exact hu

variable (E : Fin N → Fin d ⊕ Fin l ≃ Fin n)

def Sound := ∀ u i, pick u = some i → ∀ j a,
  L (u j) (internal (E i) g p a) = 0

theorem branch_stable (hs : Sound g p L pick E) (i : Fin N) :
    stable (E i) g p (branch g p L coins T pick (some i)) := by
  intro a X
  simp only [liftObserver, branch, readView_storeTranscript]
  congr 1
  funext c
  apply keep_eq
  intro u hu j
  simp only [map_add, hs u i hu j a, add_zero]

theorem adaptive_bound [Fintype C] [NeZero N] (χ : ProbComp (ZMod q)) (hs : Sound g p L pick E) :
    advantage g n p χ (observe g p L coins T) ≤
      |delta (real g n p χ) (ideal g n p) (branch g p L coins T pick none)| +
      (N:ℝ) * LearningWithErrors.realAdvantage (binary d (errorCount g n p) χ)
        (pooled g p E (fun i ↦ branch g p L coins T pick (some i))) +
      LearningWithErrors.realAdvantage (binary n (errorCount g n p) χ)
        (liftObserver g n p (observe g p L coins T)) :=
  bound g p χ E _ _ _ (branch_stable g p L coins T pick E hs) (decompose g p L coins T pick)

end FormalProof4FHE.LWE.GSWOneCircular.Avoid
