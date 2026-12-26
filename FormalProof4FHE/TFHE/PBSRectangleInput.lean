module
public import FormalProof4FHE.TFHE.PBSRectangleAverage
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Rectangle
open Double Triple.Dormant Fiber Smooth
theorem primary : Light (fun _ => (id : Space → Space)) := by
  have hu (x : Space) : density (id : Space → Space) x = 1 := by
    rw [density,Smooth.weight,pair_avg,Finset.expect_comm,Finset.mul_expect]
    have hh (d : Offset) : (𝔼 y, flag (blur (id : Space → Space) (y,d) = x)) =
        𝔼 y, flag (y = x) :=
      Fintype.expect_equiv (Equiv.addRight (widen d)) _ _ fun _ => rfl
    simp only [hh,Fintype.expect_const]
    rw [Fintype.expect_eq_sum_div_card,Finset.sum_eq_single x]
    · rw [flag_true rfl,mul_one_div,div_self]
      exact_mod_cast Fintype.card_ne_zero
    · exact fun _ _ h => flag_false h
    · simp only [Finset.mem_univ,not_true_eq_false,false_implies]
  simp only [Light,norm2,hu,one_pow,Fintype.expect_const]
  norm_num

theorem boot (s : Setup stock) (t : Twiddles) (r : RowWords) (i : Fin 2048) :
    Light (sample s t r i) := average_bound _ _ _ _
end Circuit.Rectangle
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
