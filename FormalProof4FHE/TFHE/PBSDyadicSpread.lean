module
public import FormalProof4FHE.TFHE.PBSDyadicMask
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

def exponent (w : Poly) := (∑ j, |(w j:ℝ)|) * maskCost u
theorem exponent_nonneg (w : Poly) : 0 ≤ exponent u w :=
  mul_nonneg (by positivity) (mask_positive u).le

variable {α : Type*} [Fintype α] [Nonempty α]

theorem grid {f : α → Poly} {d : ℤ} (h : Spreads f 8 d) (w : Poly) (hw : ∀ j, |w j| ≤ 1) :
    (𝔼 a, Real.exp ((maskUnit u*262144)*Primitive.score w (f a))) ≤
      Real.exp ((∑ j, |(w j:ℝ)|) * price (maskUnit u) 8 d) := by
  obtain ⟨g, hg⟩ := h
  choose e he using fun y : Index → Cell => hg (fun j => w j * (y j).val)
  apply perm_bound _ e
  intro a
  rw [Finset.sum_mul]
  refine le_trans ?_ (exp_product_le (fun i => cap u d (w i) (g a i))
    (fun i => cap_mgf u d _ _ (hw i)))
  apply Finset.expect_le_expect
  intro y _
  apply Real.exp_le_exp.mpr
  rw [Primitive.score,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨δ, hδ, hv⟩ := he y a i
  exact cap_le u _ _ _ _ _ (hw i) hδ (y i) hv

theorem coarse {I : Type*} [Fintype I] [Nonempty I] {f : I → Poly} (h : Spreads f) (w : Poly) (hw : ∀ j, |w j| ≤ 1) :
    (𝔼 a, Real.exp ((maskUnit u*262144)*Primitive.score w (f a))) ≤ Real.exp (exponent u w + 1/2) := by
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
  refine (grid u hf w hw).trans (Real.exp_le_exp.mpr ?_)
  exact extra u _ hs
end Circuit.Dyadic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
