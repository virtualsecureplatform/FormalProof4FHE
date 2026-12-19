module
public import FormalProof4FHE.TFHE.PBSSchurDigit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Schur
open Double Triple.Dormant Fiber Smooth Rectangle
theorem sum_rate (a : ℤ) : (∑ t, rate a t) ≤ ((8064:ℝ)/1000)^6 * 10 * rent a := by
  have h (r : Fin 7) : (∑ t, (payment (last r) (idx a r) t:ℝ)) ≤
      (scale (last r):ℝ)/1000 * (value (last r) (idx a r):ℝ) := by
    have h₀ : (1000:ℝ) * ∑ t, (payment (last r) (idx a r) t:ℝ) ≤
        (scale (last r):ℝ) * (value (last r) (idx a r):ℝ) := by
      exact_mod_cast table (last r) (idx a r)
    linarith
  unfold rate
  rw [← Fintype.prod_sum (κ := fun _ : Fin 7 => Rest)
    (fun r t => (payment (last r) (idx a r) t:ℝ))]
  refine le_trans (Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (fun r _ => h r)) ?_
  rw [Finset.prod_mul_distrib,rent]
  have he : (∏ r, (scale (last r):ℝ)/1000) = ((8064:ℝ)/1000)^6 * 10 := by
    norm_num [Fin.prod_univ_succ,scale,last]
  rw [he]

def code (b c d : ℤ) : TailCode := fun r => (idx b r,idx c r,idx d r)

theorem rate_eq (a b c d : ℤ) (hu : alternating a b c d = 0)
    (ht : Rectangle.tag a - Rectangle.tag b - Rectangle.tag c + Rectangle.tag d = 0) :
    rate a (code b c d) = rent d := by
  refine Finset.prod_congr rfl fun r _ => ?_
  have he : legal (last r) (idx a r,code b c d r) = true :=
    (pack a b c d (by rw [hu]) ht r).2
  rw [payment,ite_eq_left he]
  rfl

end Circuit.Schur
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
