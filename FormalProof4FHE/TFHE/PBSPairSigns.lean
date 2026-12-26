module
public import FormalProof4FHE.TFHE.PBSPairEnergy
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Pair
open Double Triple.Dormant Transcript
open scoped Classical
open Signed (Fingerprint marks)
open CellShift (norm2 volume sample)
open Sparse (query start)
variable (s : Setup stock) (t : Twiddles) (r : RowWords) (reuse : Bool)
variable (p : Z) (R : RingTape) (a : Cipher)
set_option exponentiation.threshold 18000

def records (u : Vector) := marks (Sparse.query s t r reuse p R a u)

def cost := norm2 (sample s t r (start s p) reuse R) * volume

theorem nonneg : 0 ≤ cost s t r reuse p R :=
  mul_nonneg (CellShift.norm_nonneg _) (by unfold CellShift.volume;positivity)

theorem signed_energy : energy (records s t r reuse p R a) ≤ cost s t r reuse p R :=
  moment (records s t r reuse p R a) (fun z => CellShift.window (CellShift.location reuse a z))
    (sample s t r (start s p) reuse R) (fun u d => CellShift.contain reuse _ a _ rfl d)
    (by unfold CellShift.volume;positivity) fun _ => CellShift.window_bound _

theorem mean_cost :
    (𝔼 R, cost s t r reuse p R) ≤ (867/1000) / 2^5465 := by
  rw [show (𝔼 R, cost s t r reuse p R) =
    (𝔼 R, norm2 (sample s t r (start s p) reuse R)) * volume from
      (Finset.expect_mul _ _ _).symm]
  exact (mul_le_mul_of_nonneg_right (CellShift.average s t r (start s p) reuse)
    (by unfold CellShift.volume;positivity)).trans CellShift.numeric

/-- Both probes reuse the entire ring tape and row errors. The other
operand can depend arbitrarily on that same tape. -/
theorem same (A : RingTape → Cipher) :
    (𝔼 R, 𝔼 u, 𝔼 v, flag
      (records s t r reuse p R (A R) u = records s t r reuse p R (A R) v)) ≤ 1/2^5465 := by
  simp only [collision]
  refine (Finset.expect_le_expect fun R _ => signed_energy s t r reuse p R (A R)).trans ?_
  exact (mean_cost s t r reuse p).trans (by norm_num)
end Circuit.Pair
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
