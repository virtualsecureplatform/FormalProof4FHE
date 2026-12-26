module
public import FormalProof4FHE.TFHE.PBSDyadicTest
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Dyadic
open Triple.Dormant Energy
variable (u : Rate)

def bodyUpper (w x : ℤ) (y : Fin 64) :=
  if w = 0 then 0 else bodyUnit u * (256*(Tilt.BodyGrid.cell 34 (w*x) y).val - 8192 + 324)

theorem body_mgf (w x : ℤ) (hw : |w| ≤ 1) :
    (𝔼 y, Real.exp (bodyUpper u w x y)) ≤ Real.exp (|(w:ℝ)| * bodyCost u) := by
  by_cases h : w = 0
  · simp [bodyUpper,h]
  have hw' : |(w:ℝ)| = 1 := by
    exact_mod_cast (show |w| = 1 by have := abs_pos.mpr h; omega)
  simp only [bodyUpper,ite_eq_right h,hw',one_mul]
  simpa only [bodyCost,show (256:ℝ)+2*34 = 324 by norm_num] using
    perm (bodyUnit u) 256 34 6 (by norm_num) (Tilt.BodyGrid.cell 34 (w*x))

theorem body_le (w x v δ : ℤ) (hw : |w| ≤ 1) (hδ : |δ| ≤ 34)
    (y : Fin 64) (hv : v ≡ x + 256 * (w * y.val) + δ [ZMOD 2^32]) :
    bodyUnit u*((w:ℝ) * roundingError v 14) ≤ bodyUpper u w x y := by
  unfold bodyUpper
  split
  · subst w;norm_num
  next hn =>
    have h := (Int.cast_le (R := ℝ)).mpr (Tilt.BodyGrid.sawtooth 34 w x v δ hw hn hδ y hv)
    push_cast at h
    linarith only [mul_le_mul_of_nonneg_left h (body_pos u).le]

theorem body_grid {α : Type*} [Fintype α] [Nonempty α] {f : α → Poly}
    (h : Spreads f 256) (w : ℤ) (hw : |w| ≤ 1) (j : Index) :
    (𝔼 a, Real.exp (bodyUnit u*((w:ℝ) * roundingError (f a j) 14))) ≤
      Real.exp (|(w:ℝ)| * bodyCost u) := by
  obtain ⟨g, hg⟩ := h
  choose e he using fun y : Fin 64 => hg (fun _ => w * y.val)
  apply perm_bound _ e
  intro a
  refine le_trans ?_ (body_mgf u w (g a j) hw)
  apply Finset.expect_le_expect
  intro y _
  obtain ⟨δ, hδ, hv⟩ := he y a j
  exact Real.exp_le_exp.mpr (body_le u w (g a j) _ _ hw hδ y hv)
end Circuit.Dyadic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
