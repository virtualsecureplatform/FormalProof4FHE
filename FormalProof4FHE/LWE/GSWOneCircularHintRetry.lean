import FormalProof4FHE.LWE.GSWOneCircularHintBlocks

/-! # Conditional success amplification, with explicit loss for poor first columns -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Blocks

variable {q n r : ℕ} [NeZero q] (χ : ProbComp (ZMod q))
  (F : Draw q n (r+1) → Prop)

def poor (p : ℕ) (x : Seed q n) :=
  (p:ℝ) * Pr[fun A ↦ F (x.1, small x A) | ProbComp.sampleIID r (column n χ)].toReal < 1

def nonePass (m : ℕ) (t : Draw q n (m*r+1)) :=
  ∀ b : Fin m, ¬F (t.1, slice t.2 b)

theorem retry {α : Type} [Finite α] (P : ProbComp α) (f : α → Prop) {p d : ℕ}
    (h : 1 ≤ (p:ℝ) * Pr[f | P].toReal) :
    (d:ℝ)^2 * Pr[fun Y ↦ ∀ b, ¬ f (Y b) | ProbComp.sampleIID (d^2*p) P].toReal ≤ 1 := by
  have ht := congrArg ENNReal.toReal (probEvent_compl P f)
  rw [ENNReal.toReal_add probEvent_ne_top probEvent_ne_top] at ht
  simp only [probFailure_eq_zero, tsub_zero, ENNReal.toReal_one] at ht
  have he := FiniteProduct.probEvent_fin_mOfFn_forall (d^2*p) (fun _ ↦ P)
    (fun _ a ↦ ¬f a)
  rw [ProbComp.sampleIID, he, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow]
  exact IntervalCover.repetition ENNReal.toReal_nonneg ENNReal.toReal_nonneg ht h

theorem none_le (p d : ℕ) (hd : 0 < d) :
    Pr[nonePass F (d^2*p) | Pair.instanceDraw n (d^2*p*r+1) χ].toReal ≤
      Pr[poor χ F p | seed n χ].toReal + ((d:ℝ)^2)⁻¹ := by
  have h := probEvent_congr' (p := nonePass F (d^2*p)) (q := nonePass F (d^2*p))
    (fun _ _ ↦ Iff.rfl) (grouped_law (n := n) (r := r) (m := d^2*p) χ)
  rw [h, grouped]
  have hp : 0 < (d:ℝ)^2 := by positivity
  refine le_trans (b := (Pr[poor χ F p | seed n χ] + ENNReal.ofReal ((d:ℝ)^2)⁻¹).toReal)
    (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨probEvent_ne_top, ENNReal.ofReal_ne_top⟩)
      (probEvent_bind_le_probEvent_add ?_)) ?_
  · intro x _ hx
    have hmap := probEvent_bind_pure_comp
      (ProbComp.sampleIID (d^2*p) (ProbComp.sampleIID r (column n χ)))
      (joined x) (nonePass F (d^2*p))
    simp only [Function.comp_def] at hmap
    rw [hmap]
    simp only [nonePass, slice_joined]
    rw [← ENNReal.toReal_le_toReal probEvent_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity), ← one_div, le_div_iff₀' hp]
    exact retry (d := d) (ProbComp.sampleIID r (column n χ)) (fun A ↦ F (x.1,small x A))
      (not_lt.mp hx)
  · rw [ENNReal.toReal_add probEvent_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)]

theorem threshold (p : ℕ) (hn : 0 < n)
    (h : (n:ℝ)^2 * Pr[poor χ F p | seed n χ].toReal ≤ 1/4) :
    (n:ℝ)^2 * Pr[nonePass F ((2*n)^2*p) |
      Pair.instanceDraw n ((2*n)^2*p*r+1) χ].toReal ≤ 1/2 := by
  refine (mul_le_mul_of_nonneg_left (none_le χ F p (2*n) (by positivity)) (sq_nonneg _)).trans ?_
  rw [mul_add, Nat.cast_mul, Nat.cast_ofNat]
  have he : (n:ℝ)^2 * ((2*(n:ℝ))^2)⁻¹ = 1/4 := by field_simp; norm_num
  linarith

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Blocks
