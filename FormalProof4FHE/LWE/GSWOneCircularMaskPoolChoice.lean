import FormalProof4FHE.LWE.GSWOneCircularMaskPoolEnergy

/-! # Choosing an auxiliary block separately for each final product -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Block.Pool
open Restriction Prediction GSWSampling GSWSelfKey PairRank

variable {q d n : ℕ} [NeZero q] (e a : LayoutAt d n)
  (g : GSWGadget.Parameters q) (p : ℕ) (hg : 0 < g.levels)
  (χ : ProbComp (ZMod q)) (D : Observer g n p) (f : LayoutAt d n) (u : Triangle.Index d)
local notation "M" => errorCount g n p
local notation "Mat" => Masks q n M
local notation "V" => (Fin M → ZMod q)

theorem commute (F : V → ℝ) (x : V) :
    average e g p (average a g p F) x = average a g p (average e g p F) x := by
  unfold average
  rw [Finset.expect_comm]
  simp_rw [add_right_comm x (Orbit.spread e g p _) (Orbit.spread a g p _)]

theorem exchange (A : Mat) (x : V) :
    diff g p χ (residual a g p hg (residual e g p hg D)) f u A x =
    diff g p χ (residual e g p hg (residual a g p hg D)) f u A x := by
  have h (b c : LayoutAt d n) :
      average b g p (diff g p χ (residual c g p hg D) f u A) x =
        (average b g p (diff g p χ D f u A) x -
          average b g p (average c g p (diff g p χ D f u A)) x) / 2 := by
    unfold average
    simp only [diff_residual, average, div_eq_mul_inv, ← Finset.expect_mul,
      Finset.expect_sub_distrib]
  rw [diff_residual, diff_residual e g p hg χ (residual a g p hg D), h, h,
    diff_residual, diff_residual, commute e a]
  ring

theorem loss_eq (B : Observer g n p)
    (h : ∀ A x, diff g p χ D f u A x = diff g p χ B f u A x) :
    loss f g p χ D u = loss f g p χ B u := by
  have hr : rows f g p χ D u = rows f g p χ B u := by
    unfold rows
    congr 2
    exact funext fun A ↦ funext (h A)
  unfold diff at h
  have hr' : localRank f g p χ D u = localRank f g p χ B u :=
    congrArg (fun W : Submodule ℝ (V → ℝ) ↦ Module.finrank ℝ W) hr
  simp only [loss, hr', size_eq, h]

theorem twice :
    2 * loss f g p χ (residual e g p hg D) u ≤ loss f g p χ D u := by
  have h := loss_budget g p hg χ D f u [e]
  simp only [List.length_cons, List.length_nil, zero_add, pow_one, rest, removed,
    mul_zero, add_zero] at h
  have hs := size_nonneg g p χ (Orbit.randomize e g p hg D) f u
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  exact (le_add_of_nonneg_right (by positivity)).trans h

variable (l : List (LayoutAt d n))

theorem chain :
    2^l.length * loss f g p χ (rest g p hg l D) u ≤ loss f g p χ D u := by
  induction l generalizing D with
  | nil => simp [rest]
  | cons b l ih =>
    rw [rest, List.length_cons, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih _) (by norm_num)).trans (twice b g p hg χ D f u)

theorem choose (h : e ∈ l) :
    2^l.length * loss f g p χ (rest g p hg l D) u ≤
      2 * loss f g p χ (residual e g p hg D) u := by
  induction l generalizing D with
  | nil => simp at h
  | cons b l ih =>
    rw [rest, List.length_cons, pow_succ', mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rcases List.mem_cons.mp h with rfl | ht
    · exact chain g p hg χ _ f u l
    refine (ih _ ht).trans ?_
    rw [loss_eq g p χ _ f u _ (exchange b e g p hg χ D f u)]
    exact twice b g p hg χ _ f u

open Extrapolate Tangent.Clique
theorem selected (b : Triangle.Index d → LayoutAt d n) (hb : ∀ i, b i ∈ l) :
    |Direct.curve g p χ D ∅ - 4 * 2^l.length *
      delta (LearningWithErrors.distr (binary d M χ))
        (LearningWithErrors.uniformDistr (binary d M χ)) (pooled g p hg f l D)| ≤
      2 * ∑ i, loss f g p χ (residual (b i) g p hg D) i := by
  refine (Pool.bound g p hg χ D f l).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ choose (b i) g p hg χ D f i l (hb i)

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

theorem of_selected {r : ℕ → ℕ}
    (F : ∀ k, LayoutAt (r k) (dimension k))
    (L : ∀ k, List (LayoutAt (r k) (dimension k)))
    (B : ∀ k, ViewObserver k)
    (b : ∀ k, Triangle.Index (r k) → LayoutAt (r k) (dimension k))
    (hb : ∀ k i, b k i ∈ L k)
    (P : Polynomial ℕ) (hp : ∀ k, 4 * 2^(L k).length ≤ P.eval k)
    (hc : negligible (fun k ↦ ENNReal.ofReal (cost F L B k)))
    (ht : negligible (fun k ↦ ENNReal.ofReal (∑ i, loss (F k) (native k) (publicSamples k)
      (fresh k) (residual (b k i) (native k) (publicSamples k) (Orbit.levels k) (B k)) i))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (B k))) := by
  rw [circular_iff F L B P hp hc]
  refine negligible_of_le ?_ (negligible_ofReal_add ht ht)
  intro k
  apply ENNReal.ofReal_le_ofReal
  rw [remaining, ← identity, mixed, ← sub_sub_cancel (Direct.curve (native k)
    (publicSamples k) (fresh k) (B k) ∅) (_ * _), exact_gap, ← two_mul]
  exact selected (native k) (publicSamples k) (Orbit.levels k) (fresh k) (B k)
    (F k) (L k) (b k) (hb k)

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Block.Pool
