import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackSampler

/-! # Boolean cost of checking samples of arbitrary candidate circuits -/

namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate.Sampler.Gates
open Prediction Security GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Builds Signals combine bank)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open IntervalCover.Circuit.Gates.Validation (every)
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "S" => Circuit.wires k
local notation "V" => View k

open Distinct (Seeds)
open Distinct.Gates (equality)

abbrev Generator (j : ℕ) := View j → Map (dimension j)
def Small (j : ℕ) (r : Generator j) (B : Polynomial ℕ) :=
  ∀ (a : Secret j) (l : Fin (dimension j)),
    Builds (Circuit.wires j) {fun v ↦ r v a l} (B.eval j)

variable (p : Plan k) (f : Guess k) (r : Generator k) {P B : Polynomial ℕ}
  (hf : ∀ i, Builds (Circuit.wires k) {fun v ↦ f v i} (P.eval k)) (hr : Small k r B)

noncomputable def base (P B : Polynomial ℕ) :=
  size * B + Feedback.Gates.budget P 1 + B

noncomputable def check (P B : Polynomial ℕ) :=
  let b := base P B
  size * (b+b+1+1)

noncomputable def budget (P B M : Polynomial ℕ) :=
  check P B + M * (check P B + 1 + 1) + 1

include hf hr

theorem valid (a : Secret k) : Builds S
    {fun v ↦ decide (step k p f v (r v a) = r v a)}
    ((check P B).eval k) := by
  let u := fun v ↦ r v a
  have hi : Builds S (Feedback.Gates.state k u) (N * (B).eval k) := by
    have h := bank (fun l v ↦ u v l) (hr a)
    simpa only [Fintype.card_fin,zero_add] using!
      Builds.parallel (Builds.wires (show S ⊆ S from Set.Subset.rfl)) h
  simp only [check,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,size_eq]
  apply equality k (b := (base P B).eval k) (fun v ↦ step k p f v (u v)) u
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
  exact (hr a l).budget (Nat.le_add_left _ _)

theorem compiled (M : Polynomial ℕ) (a : Seeds N (M.eval k)) (i : Fin (M.eval k)) :
    Builds S {fun v ↦ Sampler.test (step k p f v) (r v) a i} ((budget P B M).eval k) := by
  let u := fun j ↦ fun v ↦ r v (a j)
  have h (j) : Builds S {fun v ↦ decide (j ≠ i → u j v ≠ u i v)} ((check P B).eval k + 1) := by
    by_cases hj : j = i
    · simp only [hj,ne_eq,not_true_eq_false,false_implies,decide_true]
      exact .budget (.constant _ _) (Nat.zero_le _)
    have ho (l r) : Builds S {fun v ↦ u l v r} ((base P B).eval k) := by
      simp only [base,Polynomial.eval_add]
      exact (hr (a l) r).budget (Nat.le_add_left _ _)
    have hs := equality k (u j) (u i) (ho j) (ho i)
    have he (v) : decide (j ≠ i → u j v ≠ u i v) = !decide (u j v = u i v) := by simp [hj]
    simp only [he,check,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,size_eq]
    exact combine hs (.constant _ false) (fun z _ ↦ !z)
  have hu := every (fun j v ↦ j ≠ i → u j v ≠ u i v) h
  rw [Fintype.card_fin] at hu
  simp only [budget,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one]
  convert combine (valid k p f r hf hr (a i)) hu (· && ·) using 2
  funext v
  apply congrArg (fun z ↦ _ && z)
  exact decide_eq_decide.mpr Iff.rfl

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate.Sampler.Gates
