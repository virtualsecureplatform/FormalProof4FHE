module
public import FormalProof4FHE.TFHE.PBSSchurInvoice
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Schur
open Double Triple.Dormant Fiber Smooth Rectangle
variable {α β : Type} [Fintype α] [Fintype β] [Nonempty β]

omit [Nonempty β] in
theorem on_image (f : α → β) (x : α) : 0 < weight f (f x) := by
  classical
  let : Nonempty α := ⟨x⟩
  let : Nonempty β := ⟨f x⟩
  apply mul_pos (by exact_mod_cast Fintype.card_pos)
  rw [Fintype.expect_eq_sum_div_card]
  refine div_pos (Finset.sum_pos' (fun _ _ => flag_nonneg _) ⟨x,Finset.mem_univ _,?_⟩)
    (by exact_mod_cast Fintype.card_pos)
  rw [flag_true rfl]
  norm_num

/-- Counting by the uniform image support with its actual multiplicity removed. -/
theorem remove (f : α → β) (g : β → ℝ) (hg : ∀ y, 0 ≤ g y) :
    (𝔼 x, g (f x) / weight f (f x)) ≤ 𝔼 y, g y := by
  rw [←Smooth.change f (fun y => g y / weight f y)]
  refine Finset.expect_le_expect fun y _ => ?_
  by_cases h : weight f y = 0
  · rw [h,zero_mul]
    exact hg _
  exact le_of_eq (by field_simp)

variable (f : α → β) (h : α → ℝ) (hh : ∀ x, 0 < h x)
  (P : α → α → Prop) (B : α → β → ℝ)
  (hb : ∀ x y, 0 ≤ B x y) (hs : ∀ x y, P x y → h y ≤ B x (f y))

def factorAt (x : α) := weight f (f x) / h x

omit [Nonempty β] in
include hh in
theorem factor_pos (x : α) : 0 < factorAt f h x :=
  div_pos (on_image f x) (hh x)

include hh hb hs in
theorem side (q : ℝ) (hq : ∀ x, (𝔼 y, B x y) ≤ q * h x) (x : α) :
    (𝔼 y, flag (P x y) * (factorAt f h x / factorAt f h y)) ≤ q * weight f (f x) := by
  have hu := factor_pos f h hh x
  refine le_trans (b := factorAt f h x * 𝔼 y, B x (f y) / weight f (f y)) ?_ ?_
  · rw [Finset.mul_expect]
    refine Finset.expect_le_expect fun y _ => ?_
    rw [div_eq_mul_inv,← mul_assoc, mul_comm (flag _),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hu.le
    rw [factorAt,inv_div]
    by_cases hp : P x y
    · rw [flag_true hp,one_mul]
      exact div_le_div_of_nonneg_right (hs _ _ hp) (weight_nonneg _ _)
    rw [flag_false hp,zero_mul]
    exact div_nonneg (hb _ _) (weight_nonneg _ _)
  refine (mul_le_mul_of_nonneg_left ((remove f (B x) (hb x)).trans (hq x)) hu.le).trans ?_
  unfold factorAt
  have hx := hh x
  exact le_of_eq (by field_simp)

end Circuit.Schur
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
