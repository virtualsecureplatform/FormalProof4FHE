module
public import FormalProof4FHE.TFHE.PBSRenewalOnce
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Paired
open Triple.Dormant Energy
set_option exponentiation.threshold 8192
open Merge (Key Frame)
variable (t : Twiddles) (k : Secret) (r : RowWords) (j : Fin 2048) (w : Frame)

def silent (t : Twiddles) (z w : Frame) (a : Key) :=
  ¬ active (Interior.combined t z w a)

theorem compare (R : RingTape) (v : Vector) :
    Signed.marks (Interior.combined t (j,Transport.angles v) w (k,R,0,r)) =
      Signed.marksAt (secret k) t r false (fun U => Merge.result t (k,U,0,r) w) j R v := by
  let a := Transport.angles v
  have h := Stride.trace_same (secret k) t r R j (Transport.same (Merge.bins a))
  have he : Merge.result t (k,R,0,r) (j,a) =
      extractCipher ((Double.refTrial (secret k) t r v j).state R stock.n) := by
    unfold Merge.result Double.refTrial
    rw [h.1]
  rw [Interior.combined,he]
  rfl

theorem idle_cell :
    (𝔼 R, 𝔼 a, flag (silent t (j,a) w (k,R,0,r))) ≤ 1/2^2075 := by
  let T := fun (_ : RingTape) (_ : Unit) => (0 : Signed.Fingerprint)
  let f := fun U => Merge.result t (k,U,0,r) w
  have h := Smooth.mark_cell (secret k) t r false f j T (m := 0) (by decide)
  refine le_trans (b := 𝔼 R, 2^630 *
    (𝔼 v, flag (silent t (j,Transport.angles v) w (k,R,0,r)))) ?_ ?_
  · exact Finset.expect_le_expect fun R _ =>
      Merge.expand_mean (fun a => silent t (j,a) w (k,R,0,r))
  rw [← Finset.mul_expect]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2^630 by positivity)).trans ?_)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine Finset.expect_le_expect fun R _ => Finset.expect_le_expect fun v _ => ?_
    apply monoFlag
    intro hv
    exact ⟨(),(compare t k r j w R v).symm.trans (Merge.idle_marks _ hv)⟩
  norm_num
end Circuit.Paired
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
