import FormalProof4FHE.LWE.GSWOneCircularSketchTree
import FormalProof4FHE.LWE.GSWOneCircularHybridFamily
import FormalProof4FHE.LWE.GSWOneCircularWeighted

/-! # Pooling branches invariant under different hidden blocks -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Avoid
open GSWSampling Restriction Extrapolate GSWStoredSecurityView

variable {q n d l N : ℕ} [NeZero q] (e : Fin d ⊕ Fin l ≃ Fin n)
  (g : GSWGadget.Parameters q) (p : ℕ) (χ : ProbComp (ZMod q))
local notation "M" => errorCount g n p

def stable (D : Observer g n p) := ∀ (a : Fin d → Bool)
    (X : BatchTranscript (ZMod q) n M),
    liftObserver g n p D (X.1, X.2 + internal e g p a) = liftObserver g n p D X

theorem simulate (D : Observer g n p) (h : stable e g p D) :
    delta (LearningWithErrors.distr (binary d M χ))
      (LearningWithErrors.uniformDistr (binary d M χ)) (reduce e g p D) =
      delta (real g n p χ) (ideal g n p) D := by
  have he : game e g p χ D (internal e g p) = game e g p χ D 0 := by
    simp only [game, reduce, Pi.zero_apply]
    congr 1
    funext a
    congr 1
    funext A
    congr 1
    funext f
    congr 1
    funext b
    congr 1
    funext B
    rw [extend_eq, extend_eq, add_zero, add_right_comm _ (internal e g p a) f]
    exact h a (_, _)
  have hr := full e g p χ D
  rw [he, erased] at hr
  unfold delta score
  erw [probOutput_congr rfl hr, probOutput_congr rfl (uniform e g p χ D)]

variable [NeZero N] (E : Fin N → Fin d ⊕ Fin l ≃ Fin n)
  (B : Fin N → Observer g n p)

def pooled := draw (fun i ↦ reduce (E i) g p (B i))

theorem pooled_eq (h : ∀ i, stable (E i) g p (B i)) :
    ∑ i, delta (real g n p χ) (ideal g n p) (B i) =
      (N:ℝ) * delta (LearningWithErrors.distr (binary d M χ))
        (LearningWithErrors.uniformDistr (binary d M χ)) (pooled g p E B) := by
  rw [pooled, delta_draw, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N))]
  exact Finset.sum_congr rfl fun i _ ↦ (simulate (E i) g p χ (B i) (h i)).symm

theorem bound (D R : Observer g n p)
    (hs : ∀ i, stable (E i) g p (B i))
    (h : ∀ x, Sketch.accept (D x) = Sketch.accept (R x) + ∑ i, Sketch.accept (B i x)) :
    advantage g n p χ D ≤ |delta (real g n p χ) (ideal g n p) R| +
      (N:ℝ) * LearningWithErrors.realAdvantage (binary d M χ) (pooled g p E B) +
      LearningWithErrors.realAdvantage (binary n M χ) (liftObserver g n p D) := by
  have hh (X : ProbComp (StoredView g n p)) :
      score X D = score X R + ∑ i, score X (B i) := by
    have he := Sketch.linear X D (fun _ : Option (Fin N) ↦ (1:ℝ))
      (fun i ↦ i.elim R B) (fun x ↦ by simpa [Fintype.sum_option] using h x)
    simpa [Fintype.sum_option, Sketch.score, Sketch.accept, score] using he
  have hd : delta (real g n p χ) (ideal g n p) D =
      delta (real g n p χ) (ideal g n p) R + ∑ i, delta (real g n p χ) (ideal g n p) (B i) := by
    simp only [delta, hh, Finset.sum_sub_distrib]
    ring
  refine (advantage_le g n p χ D).trans (add_le_add ?_ le_rfl)
  change |delta (real g n p χ) (ideal g n p) D| ≤ _
  rw [hd, pooled_eq g p χ E B hs, advantage_eq_boolDistAdvantage]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, Nat.abs_cast]
  exact le_rfl

end FormalProof4FHE.LWE.GSWOneCircular.Avoid
