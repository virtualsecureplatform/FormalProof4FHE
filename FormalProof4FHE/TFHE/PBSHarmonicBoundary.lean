module
public import FormalProof4FHE.TFHE.PBSHarmonicSwitch
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Harmonic
open Triple.Dormant Transcript
variable {n : ℕ}
open scoped Classical

def edge (P : Z → Prop) (x : Z) := P x ∧ ¬ P (x+1)

def segment (P : Z → Prop) := ∀ x y, edge P x → edge P y → x = y

variable (P : Z → Prop) (k v : Z)

theorem change (p q : Prop) :
    ‖(flag q : ℂ) - flag p‖ = 2 * flag (p ∧ ¬q) + flag q - flag p := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq]
  norm_num

theorem boundary (h : segment P) :
    ∑ a, flag (edge P a) ≤ 1 := by
  by_cases hp : ∃ a, edge P a
  · obtain ⟨a,ha⟩ := hp
    rw [Finset.sum_eq_single a,flag_true ha]
    · exact fun b _ hb => flag_false fun he => hb (h b a he ha)
    simp
  simp [not_exists.mp hp]

theorem variation (h : segment P) :
    (∑ a, ‖(flag (P (a+1)) : ℂ) - flag (P a)‖) ≤ 2 := by
  have he : (∑ a, flag (P (a+1))) = ∑ a, flag (P a) :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ => rfl
  simp only [change,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    he,add_sub_cancel_right,←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (boundary P h) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (mul_one _)

theorem difference :
    (chi k - 1) * piece P k v =
      𝔼 a, chi (k*(v-a)) * ((flag (P (a+1)) : ℂ) - flag (P a)) := by
  simp only [piece,sub_mul,one_mul,mul_sub (chi _),Finset.expect_sub_distrib,Finset.mul_expect]
  rw [sub_left_inj]
  symm
  refine Fintype.expect_equiv (Equiv.addRight (1:Z)) _ _ ?_
  intro a
  simp only [Equiv.coe_addRight,←mul_assoc,←add]
  rw [show k+k*(v-(a+1))=k*(v-a) by ring]
end Circuit.Harmonic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
