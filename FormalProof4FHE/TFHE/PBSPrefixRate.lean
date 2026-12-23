module
public import FormalProof4FHE.TFHE.PBSPrefixMenu
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Prefix
open Double Triple.Dormant Transcript
open scoped Classical
open Signed (Fingerprint marks)
open CellShift (norm2 volume sample)
open Sparse (query start)
variable (s : Setup stock) (t : Twiddles) (r : RowWords) (reuse : Bool)
variable (p : Z) (R : RingTape) (a : Cipher)
set_option exponentiation.threshold 18000

theorem hit (m : ℕ) (A : Finset Fingerprint) (hc : (A.card:ℝ) ≤ 2^(m+2758)) :
    (𝔼 u, flag (Pair.records s t r reuse p R a u ∈ A)) ≤ Sparse.rate s t r R m := by
  refine Real.le_sqrt_of_sq_le ((Pair.menu_le _ A).trans ?_)
  refine le_trans (b := Sparse.budget s t r reuse p R m) ?_ ?_
  · rw [Sparse.budget,mul_comm ((2:ℝ)^_),←mul_assoc]
    exact mul_le_mul (Pair.signed_energy _ _ _ _ _ _ _) hc (by positivity)
      (Pair.nonneg _ _ _ _ _ _)
  exact (Finset.single_le_sum (f := fun j => Sparse.budget s t r reuse j R m)
    (fun _ _ => Sparse.positive _ _ _ _ _ _ m) (Finset.mem_univ p)).trans
    (Finset.single_le_sum (f := fun b => ∑ j, Sparse.budget s t r b j R m)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => Sparse.positive _ _ _ _ _ _ m))
        (Finset.mem_univ reuse))
end Circuit.Prefix
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
