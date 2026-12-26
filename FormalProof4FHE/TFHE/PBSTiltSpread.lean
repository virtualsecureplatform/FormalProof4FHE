module
public import FormalProof4FHE.TFHE.PBSTiltMoment
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Tilt
open Triple.Dormant Energy
theorem upper_mgf (d w x : ℤ) (hw : |w| ≤ 1) :
    (𝔼 y, Real.exp (upper d w x y)) ≤
      Real.exp (|(w:ℝ)| * (14525/100000000 + 27*((d:ℝ)-34)/8388608)) := by
  by_cases h : w = 0
  · simp [upper, h]
  have hw' : |(w:ℝ)| = 1 := by
    exact_mod_cast (show |w| = 1 by have := abs_pos.mpr h; omega)
  have hp := Fintype.expect_equiv (cell d (w*x)) (fun y => Real.exp (tilt (cell d (w*x) y)))
    (fun k => Real.exp (tilt k)) (fun _ => rfl)
  rw [hw', one_mul, show (14525:ℝ)/100000000 + 27*((d:ℝ)-34)/8388608 =
    (27/64)*((8+2*(d:ℝ))/262144) + (14525/100000000 - (27/64)*(76/262144)) by ring]
  simp only [upper, ite_eq_right h, Real.exp_add, ← Finset.mul_expect, hp]
  exact mul_le_mul_of_nonneg_left grid_mgf (Real.exp_pos _).le

def exponent (w : Poly) : ℝ := (∑ j, |(w j : ℝ)|) * (14525/100000000)

theorem exponent_nonneg (w : Poly) : 0 ≤ exponent w := by unfold exponent; positivity

variable {α : Type*} [Fintype α] [Nonempty α]

theorem grid {f : α → Poly} {d : ℤ} (h : Spreads f 8 d) (w : Poly) (hw : ∀ j, |w j| ≤ 1) :
    (𝔼 a, Real.exp ((27/64)*Primitive.score w (f a))) ≤
      Real.exp ((∑ j, |(w j:ℝ)|) * (14525/100000000 + 27*((d:ℝ)-34)/8388608)) := by
  obtain ⟨g, hg⟩ := h
  choose e he using fun y : Index → Cell => hg (fun j => w j * (y j).val)
  apply perm_bound _ e
  intro a
  rw [Finset.sum_mul]
  refine le_trans ?_ (exp_product_le (fun i => upper d (w i) (g a i))
    (fun i => upper_mgf d _ _ (hw i)))
  apply Finset.expect_le_expect
  intro y _
  apply Real.exp_le_exp.mpr
  rw [Primitive.score,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨δ, hδ, hv⟩ := he y a i
  exact upper_le _ _ _ _ _ (hw i) hδ (y i) hv

theorem mgf {f : α → Poly} (h : Spreads f 8) (w : Poly) (hw : ∀ j, |w j| ≤ 1) :
    (𝔼 a, Real.exp ((27/64)*Primitive.score w (f a))) ≤ Real.exp (exponent w) := by
  simpa [exponent] using grid h w hw

/-- Before the first live update, only a coarse translation is guaranteed.
Rounding the requested displacement to 128 costs at most 64 units. -/
theorem coarse {f : α → Poly} (h : Spreads f) (w : Poly) (hw : ∀ j, |w j| ≤ 1) :
    (𝔼 a, Real.exp ((27/64)*Primitive.score w (f a))) ≤ Real.exp (exponent w + 1/2) := by
  have hf : Spreads f 8 98 := by
    obtain ⟨g,hg⟩ := h
    refine ⟨g, fun z => ?_⟩
    obtain ⟨e,he⟩ := hg (fun j => (z j+8)/16)
    refine ⟨e, fun a i => ?_⟩
    obtain ⟨δ,hd,hv⟩ := he a i
    refine ⟨128*((z i+8)/16) + δ - 8*z i, ?_, ?_⟩
    · rw [abs_le] at hd ⊢; omega
    · convert hv using 1; ring
  have hs : (∑ i, |(w i:ℝ)|) ≤ 1024 := by
    refine (Finset.sum_le_sum (g := fun _ => (1:ℝ)) (fun i _ => by exact_mod_cast hw i)).trans ?_
    simp [Index]
  refine (grid hf w hw).trans (Real.exp_le_exp.mpr ?_)
  unfold exponent
  push_cast
  linarith


end Tilt
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
