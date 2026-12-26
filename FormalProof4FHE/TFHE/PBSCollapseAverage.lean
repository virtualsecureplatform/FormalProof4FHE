module
public import FormalProof4FHE.TFHE.PBSCollapsePerm
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Collapse
open Triple.Dormant
variable {X : Type} [DecidableEq X] [Fintype X] [Nonempty X]

theorem pairs (x y : X) (hy : x ≠ y) (f : X → X → ℝ) :
    (𝔼 z, f z z) + (Fintype.card X - 1:ℝ) *
      (𝔼 s : Equiv.Perm X, f (s x) (s y)) = 𝔼 z, ∑ u, f z u := by
  let p := fun z => 𝔼 s : Equiv.Perm X, f (s x) (s z)
  have he (z : X) : p z = p y + if z = x then p x - p y else 0 := by
    by_cases hz : z = x
    · subst z;rw [ite_eq_left rfl];ring
    rw [ite_eq_right hz,add_zero]
    exact off x z y (Ne.symm hz) hy f
  have hd : (𝔼 z, f z z) = p x := (image x (fun z => f z z)).symm
  rw [hd,←total x f]
  change p x + _ * p y = ∑ z, p z
  rw [Finset.sum_congr rfl (fun z _ => he z)]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

omit [DecidableEq X] [Nonempty X] in
theorem atom (x : X) :
    (𝔼 y, flag (y = x)) = (1:ℝ) / Fintype.card X := by
  rw [Fintype.expect_eq_sum_div_card,Finset.sum_eq_single x]
  · rw [flag_true rfl]
  · exact fun _ _ h => flag_false h
  simp

theorem flat (f : X → X) (h : (𝔼 x, flag (f x = x)) = (1:ℝ) / Fintype.card X) (x y : X) :
    (𝔼 s : Equiv.Perm X, flag (f (s x) = s y)) = (1:ℝ) / Fintype.card X := by
  by_cases he : x = y
  · subst y
    exact (image x (fun z => flag (f z = z))).trans h
  have hv := pairs x y he (fun z u => flag (f z = u))
  have hu (z : X) : ∑ u, flag (f z = u) = 1 := by
    rw [Finset.sum_eq_single (f z)]
    · exact flag_true rfl
    · exact fun _ _ hn => flag_false hn.symm
    simp
  simp only [h,hu,Fintype.expect_const] at hv
  have hc : (1:ℝ) < Fintype.card X := by
    exact_mod_cast Fintype.one_lt_card_iff.mpr ⟨x,y,he⟩
  apply mul_left_cancel₀ (sub_pos.mpr hc).ne'
  have hx : ((Fintype.card X:ℝ) - 1) * (1 / Fintype.card X) =
      1 - 1 / Fintype.card X := by field_simp
  rw [hx]
  linarith only [hv]
end Circuit.Collapse
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
