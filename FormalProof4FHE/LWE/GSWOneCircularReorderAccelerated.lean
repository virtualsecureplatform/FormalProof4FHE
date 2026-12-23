import FormalProof4FHE.LWE.GSWOneCircularReorderRemainder

/-! # A conditional estimate for the accelerated message cutoff -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Extrapolate BinaryGuessCheck
open Matrix Recycle Restriction GSWSelfKey GSWSampling Prediction GSWStoredSecurityView
  GSWMixedStoredView GSWQuadraticPreimage Direct.Complement

open Interaction

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {α : Type} [Fintype α] [Nonempty α] {n t d : ℕ}
  (F : α → Groups n → ℝ)

omit [Nonempty α] in
theorem blend_l1 (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    (𝔼 s, |blend (F s) x|) ≤ |blend (fun S ↦ 𝔼 s, |F s S|) x| := by
  refine le_trans ?_ (le_abs_self _)
  unfold blend
  refine (Finset.expect_le_expect (s := Finset.univ) fun s _ ↦
    Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.expect_sum_comm]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  have hp : 0 ≤ massAt x S := mul_nonneg (pow_nonneg hx.1 _)
    (pow_nonneg (sub_nonneg.mpr hx.2) _)
  simp only [abs_mul,abs_of_nonneg hp,Finset.mul_expect,le_refl]

theorem remainder_l1 (ht : 2 ≤ t) (hn : n = t^2*(2*d))
    (hf : ∀ s S, |F s S| ≤ 1) (b : ℝ) (hb : 0 ≤ b)
    (hl : ∀ S : Groups n, d ≤ S.card → (𝔼 s, |F s S|) ≤ b) :
    (𝔼 s, |F s ∅ - remainder t (F s)|) ≤ (t:ℝ)^8 * (b + (1/2)^d) := by
  have he (i : ℕ) : (𝔼 s, |blend (F s) (pointAt t i)|) ≤ b + (1/2)^d := by
    have hx := rate ht (Polynomial.Chebyshev.node (reach t) i)
      Polynomial.Chebyshev.node_mem_Icc
    refine (blend_l1 F _ hx.1).trans ?_
    refine (blend_bound (d := d) _ b hb ?_ ?_ _ hx.1).trans
      (add_le_add le_rfl (damping hn _ hx.1 hx.2))
    · intro S
      rw [abs_of_nonneg (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _)]
      exact Finset.expect_le Finset.univ_nonempty fun s _ ↦ hf s S
    · intro S hS
      rw [abs_of_nonneg (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _)]
      exact hl S hS
  simp only [breakdown,forecast]
  refine (Finset.expect_le_expect (s := Finset.univ) fun s _ ↦
    Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.expect_sum_comm]
  refine le_trans (b := ∑ i ∈ Finset.range (reach t+1),
    |lag (reach t) (edgePoint t) i| * (b + (1/2)^d)) (Finset.sum_le_sum fun i _ ↦ ?_) ?_
  · simp only [abs_mul,← Finset.expect_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)
  · rw [← Finset.sum_mul,edgePoint,total_lag]
    exact mul_le_mul_of_nonneg_right (growth ht) (by positivity)

theorem table_bounded (k : ℕ) (D : ViewObserver k) (y s : Bits (dimension k))
    (S : Groups (dimension k)) : |table k D y s S| ≤ 1 := by
  have h (X : ProbComp Bool) : Pr[= true | X].toReal ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one).trans_eq ENNReal.toReal_one
  unfold table effect score
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ ENNReal.toReal_nonneg).trans (h _),
    (sub_le_self _ ENNReal.toReal_nonneg).trans (h _)⟩

def spanSize (k u : ℕ) := u^2*(2*cubic k)

noncomputable def window (k u : ℕ) (e : Fin (spanSize k u) ↪ Fin (dimension k))
    (D : ViewObserver k) (y s : Bits (dimension k)) (S : Groups (spanSize k u)) :=
  table k D y s (S.map e)

theorem every_window (P : Polynomial ℕ) (hl : Hard cubic) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k u, 2 ≤ u → u ≤ k+1 → ∀ e : Fin (spanSize k u) ↪ Fin (dimension k),
      ∀ (D : ViewObserver k), Within P k D → ∀ y : Bits (dimension k),
        (𝔼 s, |table k D y s ∅ - remainder u (window k u e D y s)|) ≤ ε k := by
  obtain ⟨b,hb,hu⟩ := uniform_columns P hl
  have hsmall : negligible (fun k ↦ ENNReal.ofReal ((1/2)^cubic k)) := by
    refine negligible_of_le ?_ DiscreteGaussianTail.half_pow_negligible
    intro k
    have hc : k ≤ cubic k := (Nat.le_succ k).trans (Nat.le_self_pow (by decide) _)
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one (by norm_num) (by norm_num) hc)
  refine ⟨fun k ↦ ((k+1 : ℕ) : ℝ)^8 * (b k + (1/2)^cubic k),?_,?_⟩
  · refine negligible_of_le ?_ (negligible_polynomial_mul (negligible_ofReal_add hb hsmall)
      ((Polynomial.X+1)^8))
    intro k
    rw [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,
      ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),Nat.cast_pow]
  intro k u hlower hupper e D hd y
  have hn : cubic k ≤ (Finset.univ : Groups (dimension k)).card := by simpa using fits k
  have hb0 := (Finset.expect_nonneg fun s _ ↦ abs_nonneg _).trans
    (hu k D hd y Finset.univ hn)
  have h := remainder_l1 (window k u e D y) hlower (d := cubic k) rfl
    (fun s S ↦ table_bounded k D y s (S.map e)) _ hb0
    (fun S hS ↦ hu k D hd y (S.map e) (by simpa using hS))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hupper) 8)
    (add_nonneg hb0 (by positivity)))
  simpa only [window,Finset.map_empty] using h

theorem full_span (k : ℕ) : dimension k = spanSize k (k+1) := by
  rw [← Flip.Original.size_eq]
  simp only [Flip.Original.size, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,spanSize,cubic]
  ring

theorem accelerated (P : Polynomial ℕ) (hl : Hard cubic) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k ≥ 1, ∀ (D : ViewObserver k), Within P k D → ∀ y : Bits (dimension k),
        (𝔼 s, |table k D y s ∅ - remainder (k+1) (table k D y s)|) ≤ ε k := by
  obtain ⟨b,hb,hu⟩ := every_window P hl
  refine ⟨b,hb,?_⟩
  intro k hk D hd y
  have h (n : ℕ) (hn : n = dimension k)
      (h' : ∀ e : Fin n ↪ Fin (dimension k),
        (𝔼 s, |table k D y s ∅ - remainder (k+1) (fun S ↦ table k D y s (S.map e))|) ≤ b k) :
      (𝔼 s, |table k D y s ∅ - remainder (k+1) (table k D y s)|) ≤ b k := by
    subst n
    simpa using h' (Function.Embedding.refl _)
  exact h _ (full_span k).symm (fun e ↦ hu k (k+1) (by omega) le_rfl e D hd y)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
