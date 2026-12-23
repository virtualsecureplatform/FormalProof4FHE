import FormalProof4FHE.LWE.GSWOneCircularSpectrumFamily

/-! # Grouping the Walsh spectrum by restriction to a set of coordinates -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Parity
open Prediction Restriction GSWSampling GSWStoredSecurityView

variable {q n d l : ℕ} [NeZero q] (E : Fin d ⊕ Fin l ≃ Fin n)
  (χ : ProbComp (ZMod q)) (g : GSWGadget.Parameters q) (p : ℕ) (D : Observer g n p)

theorem walsh_join (a w : Bits d) (b y : Bits l) :
    walsh (join E Bool (a,b)) (join E Bool (w,y)) = walsh a w * walsh b y := by
  unfold walsh
  rw [← E.prod_comp, Fintype.prod_sum_type]
  simp [join]

include E in
theorem bits_card :
    (Fintype.card (Bits n) : ℝ) = Fintype.card (Bits d) * (Fintype.card (Bits l) : ℝ) := by
  rw [← Fintype.card_congr (join E Bool), Fintype.card_prod, Nat.cast_mul]

def extendMask (w : Bits d) := join E Bool (w, emptyBits)

noncomputable def fiber (a : Bits d) :=
  ∑ b : Bits l, coefficient χ g p D (join E Bool (a,b))

include E in
theorem grouped :
    advantage g n p χ D = |∑ a, fiber E χ g p D a| := by
  rw [inversion, ← (join E Bool).sum_comp, Fintype.sum_prod_type]
  rfl

theorem fiber_eq (a : Bits d) :
    fiber E χ g p D a =
      (∑ w, (walsh a w : ℝ) * gap χ g p D (extendMask E w)) /
        (Fintype.card (Bits d) : ℝ) := by
  unfold fiber coefficient
  rw [← Finset.sum_div, Finset.sum_comm, ← (join E Bool).sum_comp,
    Fintype.sum_prod_type, bits_card E]
  have aux (w : Bits d) (y : Bits l) :
      (∑ b : Bits l, (walsh (join E Bool (a,b)) (join E Bool (w,y)) : ℝ) *
        gap χ g p D (join E Bool (w,y))) =
      if y = emptyBits then ((walsh a w : ℝ) * gap χ g p D (extendMask E w)) *
        Fintype.card (Bits l) else 0 := by
    simp only [walsh_join, Int.cast_mul, ← Finset.sum_mul, ← Finset.mul_sum, orthogonal]
    split <;> simp_all [extendMask, mul_right_comm]
  simp only [aux, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (by positivity)

end FormalProof4FHE.LWE.GSWOneCircular.Parity
