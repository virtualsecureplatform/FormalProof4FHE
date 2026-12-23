import FormalProof4FHE.LWE.GSWOneCircularSpan
import FormalProof4FHE.Probability.BoundedMoment

/-! # Averaging randomized answers to pairwise independent queries -/

open OracleComp
open scoped FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.Span
open BoundedMoment

theorem sum_E {A I : Type} [Fintype A] [Fintype I]
    (P : ProbComp A) (F : I → A → ℝ) :
    expectation P (fun x ↦ ∑ i, F i x) = ∑ i, expectation P (F i) := by
  simp only [expectation, Finset.mul_sum]
  exact Finset.sum_comm

theorem mono_E {A : Type} [Fintype A] (P : ProbComp A) {f g : A → ℝ} (h : ∀ x, f x ≤ g x) :
    expectation P f ≤ expectation P g :=
  Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (h x) ENNReal.toReal_nonneg

variable {G : Type} [AddCommGroup G] [Fintype G] [SampleableType G]
  (m : ℕ) (F : G → ProbComp Bool)

def answers : ProbComp (Fin (2^m) → Bool) := do
  let R ← $ᵗ Seed G m
  Fin.mOfFn (2^m) (fun i ↦ F (atIndex R i))

theorem one_answer (i : Fin (2^m)) :
    evalDist ((fun x ↦ x i) <$> answers m F) = evalDist (($ᵗ G) >>= F) := by
  unfold answers
  rw [map_bind]
  refine Eq.trans ?_ (single i F)
  refine evalDist_bind_congr' _ fun R ↦ ?_
  simpa using FiniteProduct.evalDist_map_fin_mOfFn_apply (2^m)
    (fun j ↦ F (atIndex R j)) i id

omit [Fintype G] in
theorem two_answers (i j : Fin (2^m)) (h : i ≠ j) :
    evalDist ((fun x ↦ (x i,x j)) <$> answers m F) =
      evalDist (do
        let b ← ($ᵗ G) >>= F
        let c ← ($ᵗ G) >>= F
        pure (b,c)) := by
  let K := fun x y ↦ do
    let b ← F x
    let c ← F y
    pure (b,c)
  trans evalDist (do
    let R ← $ᵗ Seed G m
    K (atIndex R i) (atIndex R j))
  · unfold answers
    rw [map_bind]
    refine evalDist_bind_congr' _ fun R ↦ ?_
    rw [map_eq_bind_pure_comp]
    exact FiniteProduct.evalDist_bind_fin_mOfFn_two_coordinates (2^m)
      (fun t ↦ F (atIndex R t)) i j h (by simp) (fun b c ↦ pure (b,c))
  rw [pair i j h K]
  simp only [K, bind_assoc]
  exact evalDist_bind_congr' _ fun _ ↦ evalDist_bind_bind_swap _ _ _

def vote (b : Bool) : ℤ := if b then 1 else -1

noncomputable def meanVote (P : ProbComp Bool) := expectation P (fun b ↦ (vote b : ℝ))

noncomputable def error (P : ProbComp Bool) (b : Bool) := (vote b : ℝ) - meanVote P

theorem centered (P : ProbComp Bool) : expectation P (error P) = 0 := by
  unfold error
  simp only [sub_eq_add_neg, expectation_add, expectation_const, meanVote, add_neg_cancel]

theorem diagonal (P : ProbComp Bool) : expectation P (fun b ↦ error P b * error P b) ≤ 1 := by
  have he (b : Bool) : error P b * error P b =
      (1 + meanVote P ^ 2) + (-2 * meanVote P) * (vote b : ℝ) := by
    cases b <;> simp [error, vote] <;> ring
  simp only [he, expectation_add, expectation_const, expectation_const_mul]
  unfold meanVote
  nlinarith [sq_nonneg (expectation P (fun b ↦ (vote b : ℝ)))]

theorem off_diagonal (P : ProbComp Bool) :
    expectation (do let b ← P; let c ← P; pure (b,c))
      (fun x ↦ error P x.1 * error P x.2) = 0 := by
  rw [expectation_bind]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  have he : (do let c ← P; pure (b,c) : ProbComp (Bool × Bool)) = (fun c ↦ (b,c)) <$> P := by
    simp [map_eq_bind_pure_comp]
  rw [he, expectation_map]
  simp only [expectation_const_mul, centered, mul_zero]

theorem moment :
    let P := ($ᵗ G) >>= F
    expectation (answers m F)
      (fun x ↦ ((∑ i, (vote (x i) : ℝ)) - (2:ℝ)^m * meanVote P)^2) ≤ 2^m := by
  intro P
  have hx (x : Fin (2^m) → Bool) :
      ((∑ i, (vote (x i) : ℝ)) - (2:ℝ)^m * meanVote P)^2 =
        ∑ i, ∑ j, error P (x i) * error P (x j) := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, error, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, sq]
  simp only [hx, sum_E]
  refine le_trans (b := ∑ _ : Fin (2^m), (1:ℝ)) (Finset.sum_le_sum ?_) (by simp)
  intro i _
  rw [Finset.sum_eq_single i]
  · have h := expectation_congr_evalDist (one_answer m F i) (fun b ↦ error P b * error P b)
    rw [expectation_map] at h
    exact h.le.trans (diagonal P)
  · intro j _ hj
    have h := expectation_congr_evalDist (two_answers m F i j hj.symm)
      (fun x ↦ error P x.1 * error P x.2)
    rw [expectation_map] at h
    exact h.trans (off_diagonal P)
  · simp

end FormalProof4FHE.LWE.GSWOneCircular.Span
