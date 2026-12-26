module
public import FormalProof4FHE.TFHE.PBSPairList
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

variable (A : Finset Sparse.Bits) (m l : ℕ)

theorem estimate (hc : A.card ≤ 2^m) (hl : m + 7130 ≤ 2*(l+2758)) :
    (𝔼 u, flag (Sparse.observed s t r reuse p R a A u))^2 ≤ Sparse.budget s t r reuse p R l := by
  let f := records s t r reuse p R a
  have hs : (𝔼 u, flag (Sparse.observed s t r reuse p R a A u)) ≤
      𝔼 u, flag (f u ∈ menu A) := by
    exact Finset.expect_le_expect fun u _ => monoFlag fun h => listed A _ h
  refine (pow_le_pow_left₀ (Finset.expect_nonneg fun _ _ => flag_nonneg _) hs 2).trans
    ((menu_le f (menu A)).trans ?_)
  rw [Sparse.budget,mul_comm ((2:ℝ)^_),←mul_assoc]
  refine mul_le_mul (signed_energy _ _ _ _ _ _ _) ?_ (by positivity) (nonneg _ _ _ _ _ _)
  exact_mod_cast size A m hc hl

theorem probability (hc : A.card ≤ 2^m) (hl : m + 7130 ≤ 2*(l+2758)) :
    (𝔼 u, flag (Sparse.observed s t r reuse p R a A u)) ≤ Sparse.rate s t r R l := by
  refine Real.le_sqrt_of_sq_le ((estimate s t r reuse p R a A m l hc hl).trans ?_)
  exact (Finset.single_le_sum (f := fun j => Sparse.budget s t r reuse j R l)
    (fun j _ => Sparse.positive _ _ _ _ _ _ l) (Finset.mem_univ p)).trans
    (Finset.single_le_sum (f := fun b => ∑ j, Sparse.budget s t r b j R l)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => Sparse.positive _ _ _ _ _ _ l))
        (Finset.mem_univ reuse))
end Circuit.Pair
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
