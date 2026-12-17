import FormalProof4FHE.LWE.GSWOneCircularReorderUniform

/-! # Selecting a translation after seeing the hidden secret -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
  Extrapolate Prediction

variable {r : ℕ → ℕ} (P N : Polynomial ℕ)

theorem selected_bound {α : Type} [Fintype α] [Nonempty α] {n : ℕ}
    (f : Fin n → α → ℝ) (pick : α → Fin n) (b : ℝ)
    (hu : ∀ i, (𝔼 s, (f i s)^2) ≤ b) :
    (𝔼 s, |f (pick s) s|) ≤ Real.sqrt (n*b) := by
  apply Real.le_sqrt_of_sq_le
  refine (mean_square _).trans ?_
  simp only [sq_abs]
  calc
    _ ≤ 𝔼 s, ∑ i, (f i s)^2 := by
      exact Finset.expect_le_expect fun s _ ↦
        Finset.single_le_sum (f := fun i ↦ (f i s)^2) (fun i _ ↦ sq_nonneg _) (Finset.mem_univ (pick s))
    _ ≤ ∑ _i : Fin n, b := by
      rw [Finset.expect_sum_comm]
      exact Finset.sum_le_sum fun i _ ↦ hu i
    _ = _ := by simp [nsmul_eq_mul]


theorem uniform_menu (hl : Hard r) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k (D : ViewObserver k), Within P k D → ∀ (e : LayoutAt r k)
        (a : Fin (N.eval k) → Part k) (t : Fin (N.eval k) → HalfAt r k)
        (pick : Bits (r k) → Fin (N.eval k)),
        (𝔼 s, |diff k D e (a (pick s)) (t (pick s)) s|) ≤ ε k := by
  obtain ⟨b,hb,hu⟩ := uniform_square P hl
  refine ⟨fun k ↦ Real.sqrt (((N.eval k : ℕ) : ℝ) * b k),?_,?_⟩
  · refine SearchFiber.decay_of_square _ (fun _ ↦ Real.sqrt_nonneg _) ?_
    refine negligible_of_le ?_ (negligible_polynomial_mul hb N)
    intro k
    by_cases h : 0 ≤ ((N.eval k : ℕ) : ℝ) * b k
    · rw [Real.sq_sqrt h, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    · simp [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h)]
  intro k D hd e a t pick
  exact selected_bound (fun i ↦ diff k D e (a i) (t i)) pick (b k)
    (fun i ↦ hu k D hd e (a i) (t i))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
