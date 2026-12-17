import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackDistinct

/-! # Boolean cost of testing a fixed point for distinctness -/

namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate.Distinct.Gates
open Prediction Security GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Builds Signals combine bank)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open IntervalCover.Circuit.Gates.Validation (every)
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "S" => Circuit.wires k
local notation "V" => View k

def eqCost (n b : ℕ) := n * (b+b+1+1)

theorem equality {b : ℕ} (x y : Guess k)
    (hx : ∀ l, Builds S {fun v ↦ x v l} b) (hy : ∀ l, Builds S {fun v ↦ y v l} b) :
    Builds S {fun v ↦ decide (x v = y v)} (eqCost N b) := by
  have he := every (fun i v ↦ x v i = y v i)
    (fun i ↦ combine (hx i) (hy i) (fun u w ↦ decide (u = w)))
  rw [Fintype.card_fin] at he
  unfold eqCost
  convert he using 2

variable (p : Plan k) (f : Guess k) {P : Polynomial ℕ}
  (hf : ∀ i, Builds (Circuit.wires k) {fun v ↦ f v i} (P.eval k))

noncomputable def base (P : Polynomial ℕ) :=
  size * Compile.budget P + Feedback.Gates.budget P 1 + Compile.budget P

noncomputable def check (P : Polynomial ℕ) :=
  let b := base P
  size * (b+b+1+1)

noncomputable def budget (P M : Polynomial ℕ) :=
  check P + M * (check P + 1 + 1) + 1

include hf

theorem output (a : Secret k) (l : Fin N) :
    Builds S {fun v ↦ solve (step k p f v) a l} ((Compile.budget P).eval k) := by
  rw [Compile.eval]
  exact Compile.output k p f hf a l

theorem valid (a : Secret k) : Builds S
    {fun v ↦ decide (step k p f v (solve (step k p f v) a) = solve (step k p f v) a)}
    ((check P).eval k) := by
  let u := Compile.guess k p f a
  have hi : Builds S (Feedback.Gates.state k u) (N * (Compile.budget P).eval k) := by
    have h := bank (fun l v ↦ u v l) (output k p f hf a)
    simpa only [Fintype.card_fin,zero_add] using!
      Builds.parallel (Builds.wires (show S ⊆ S from Set.Subset.rfl)) h
  simp only [check,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,size_eq]
  apply equality k (b := (base P).eval k) (fun v ↦ step k p f v (u v)) u
  · intro l
    have ho : Builds (Feedback.Gates.state k (fun v ↦ step k p f v (u v)))
        {fun v ↦ step k p f v (u v) l} 0 :=
      .wires (Set.singleton_subset_iff.mpr (Or.inr ⟨l,rfl⟩))
    simp only [base,Polynomial.eval_add,Polynomial.eval_mul,size_eq,
      Feedback.Gates.eval,Polynomial.eval_one,one_mul]
    exact ((hi.series (Feedback.Gates.round k p f hf u)).series ho).budget
      (Nat.add_le_add_left (Nat.zero_le _) _)
  intro l
  simp only [base,Polynomial.eval_add]
  exact (output k p f hf a l).budget (Nat.le_add_left _ _)

theorem compiled (M : Polynomial ℕ) (a : Seeds N (M.eval k)) (i : Fin (M.eval k)) :
    Builds S {fun v ↦ test (step k p f v) a i} ((budget P M).eval k) := by
  let u := fun j ↦ Compile.guess k p f (a j)
  have h (j) : Builds S {fun v ↦ decide (j ≠ i → u j v ≠ u i v)} ((check P).eval k + 1) := by
    by_cases hj : j = i
    · simp only [hj,ne_eq,not_true_eq_false,false_implies,decide_true]
      exact .budget (.constant _ _) (Nat.zero_le _)
    have ho (l r) : Builds S {fun v ↦ u l v r} ((base P).eval k) := by
      simp only [base,Polynomial.eval_add]
      exact (output k p f hf (a l) r).budget (Nat.le_add_left _ _)
    have hs := equality k (u j) (u i) (ho j) (ho i)
    have he (v) : decide (j ≠ i → u j v ≠ u i v) = !decide (u j v = u i v) := by simp [hj]
    simp only [he,check,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,size_eq]
    exact combine hs (.constant _ false) (fun z _ ↦ !z)
  have hu := every (fun j v ↦ j ≠ i → u j v ≠ u i v) h
  rw [Fintype.card_fin] at hu
  simp only [budget,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one]
  convert combine (valid k p f hf (a i)) hu (· && ·) using 2
  funext v
  apply congrArg (fun z ↦ _ && z)
  exact decide_eq_decide.mpr Iff.rfl

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate.Distinct.Gates
