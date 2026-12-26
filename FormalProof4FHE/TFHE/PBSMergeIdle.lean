module
public import FormalProof4FHE.TFHE.PBSMergeBins
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Merge
open Triple.Dormant
set_option exponentiation.threshold 8192

theorem idle_marks (c : Cipher) (h : ¬active c) : Signed.marks c = 0 := by
  have he (i : Suffix) (j : Fin stock.ksRows) :
      ksDigit stock (c (some (rear i))).toNat j = 0 := not_not.mp fun hn => h ⟨i,j,hn⟩
  funext d
  simp only [Signed.marks,coeff,he,show digitSign 0 = 0 by rfl,Int.cast_zero,zero_mul,
    Finset.sum_const_zero,neg_zero,map_zero,Pi.zero_apply]

variable (t : Twiddles) (k : Secret) (r : RowWords) (j : Fin 2048)

theorem code_follow (R : RingTape) (v : Vector) :
    follow t (j,Transport.angles v) k R r = Double.result (secret k) t r v j R := by
  have h := Stride.trace_same (secret k) t r R j
    (Transport.same (bins (Transport.angles v)))
  unfold follow result Double.result Double.refTrial
  simp only [h.1]

theorem idle_cell :
    (𝔼 R, 𝔼 a, flag (¬ active (follow t (j,a) k R r))) ≤ 1/2^2075 := by
  let T := fun (_ : RingTape) (_ : Unit) => (0 : Signed.Fingerprint)
  have h := Smooth.mark_cell (secret k) t r true (fun _ => 0) j T (m := 0) (by decide)
  refine le_trans (b := 𝔼 R, 2^630 *
    (𝔼 v, flag (¬ active (follow t (j,Transport.angles v) k R r)))) ?_ ?_
  · exact Finset.expect_le_expect fun R _ =>
      expand_mean (fun a => ¬active (follow t (j,a) k R r))
  rw [← Finset.mul_expect]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2^630 by positivity)).trans ?_)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine Finset.expect_le_expect fun R _ => Finset.expect_le_expect fun v _ => ?_
    rw [code_follow]
    exact monoFlag fun hv => ⟨(),idle_marks _ hv⟩
  norm_num

theorem idle :
    (𝔼 R, 𝔼 z : Frame, flag (¬ active (follow t z k R r))) ≤ 1/2^2075 := by
  rw [Finset.expect_comm,← Finset.univ_product_univ,Finset.expect_product]
  apply Finset.expect_le Finset.univ_nonempty
  intro c _
  rw [Finset.expect_comm]
  exact idle_cell t k r c
end Circuit.Merge
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
