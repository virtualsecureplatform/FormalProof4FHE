import FormalProof4FHE.LWE.GSWOneCircularReorderMaximum

/-! # One negligible bound for every fixed exterior and every hidden layout -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
  Extrapolate Prediction

abbrev LayoutAt (r : ℕ → ℕ) (k : ℕ) :=
  Fin (r k) ⊕ Fin (dimension k - r k) ≃ Fin (dimension k)

abbrev HalfAt (r : ℕ → ℕ) (k : ℕ) :=
  BatchTranscript (ZMod (modulus k)) (r k) (count k)

def Within (P : Polynomial ℕ) (k : ℕ) (D : ViewObserver k) :=
  Mixture (stored (native k) (publicSamples k) (dimension k) (width k)) D (P.eval k)

variable {r : ℕ → ℕ} (P : Polynomial ℕ)

theorem uniform_cost (hl : Hard r) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k (D : ViewObserver k), Within P k D → ∀ (e : LayoutAt r k) (z : Advice k),
        LearningWithErrors.realAdvantage (binary (r k) (count k + count k) (fresh k))
          (test (native k) (publicSamples k) D e z) ≤ ε k := by
  choose f hf hmax using maximum r (budget P)
  have ht : negligible (fun k ↦ ENNReal.ofReal (overhead (count k + count k) k)) := by
    simpa only [Polynomial.eval_add, rowPolynomial_eval] using
      overhead_negligible (rowPolynomial + rowPolynomial)
  refine ⟨fun k ↦ cost r k (f k) + overhead (count k + count k) k,
    negligible_ofReal_add (hl (budget P) f hf) ht,?_⟩
  intro k D hd e z
  refine (zero_narrow (r k) (narrow k) (wideRadius k) (retries k)
    (narrow_support_bound k) (test (native k) (publicSamples k) D e z)).trans (add_le_add ?_ ?_)
  · refine flood _ _ _ _ _ _ _ ?_ z
    intro a
    have hq : modulus k = 2 ^ width k := by unfold modulus width; rfl
    have hc := compile (native k) (publicSamples k) D e hq a hd
    let L := binary (r k) (count k + count k) (narrow k)
    obtain ⟨t,ht',htest⟩ := fix _ hc (LearningWithErrors.distr L) (LearningWithErrors.uniformDistr L)
    have hp : Builds (inputs r k) {t} ((budget P).eval k) := by
      rw [budget_eval]
      exact ht'
    refine le_trans ?_ (hmax k t hp)
    rw [cost,advantage_eq_boolDistAdvantage,advantage_eq_boolDistAdvantage]
    exact htest
  · unfold overhead Reduction.loss
    gcongr
    exact Nat.le_add_right _ _

noncomputable def diff (k : ℕ) (D : ViewObserver k) (e : LayoutAt r k)
    (a : Part k) (t : HalfAt r k) (s : Bits (r k)) :=
  sensitivity (native k) (publicSamples k) D e (fresh k) a t s

theorem uniform_square (hl : Hard r) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k (D : ViewObserver k), Within P k D → ∀ (e : LayoutAt r k) (a : Part k) (t : HalfAt r k),
        (𝔼 s, (diff k D e a t s)^2) ≤ ε k := by
  obtain ⟨b,hb,hu⟩ := uniform_cost P hl
  refine ⟨fun k ↦ 4 * b k,?_, fun k D hd e a t ↦
    second (native k) (publicSamples k) D e (fresh k) a t (b k) (hu k D hd e)⟩
  refine negligible_of_le ?_ (negligible_polynomial_mul hb 4)
  intro k
  rw [Polynomial.eval_ofNat, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    Nat.cast_ofNat]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
