module
public import FormalProof4FHE.TFHE.PBSGreedyMenu
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Greedy
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Signed (Fingerprint marks)
open CellShift (norm2 volume sample)
open Sparse (query start)
variable (s : Setup stock) (t : Twiddles) (r : RowWords) (reuse : Bool)
variable (p : Z) (R : RingTape) (a : Cipher)
set_option exponentiation.threshold 18000

def cool := Sparse.envelope s t r R 2655 ≤ (3/8)^2

theorem bad : (𝔼 R, flag (¬cool s t r R)) ≤ 228/2^40 := by
  have he (V) : flag (¬cool s t r V) * (3/8)^2 ≤ Sparse.envelope s t r V 2655 := by
    by_cases h : cool s t r V
    · rw [flag_false (not_not.mpr h),zero_mul]
      exact Sparse.envelope_pos _ _ _ _ _
    rw [flag_true h,one_mul]
    exact le_of_not_ge h
  have hu := (Finset.expect_le_expect (s := Finset.univ) fun V _ => he V).trans
    (Sparse.envelope_le s t r 2655)
  rw [←Finset.expect_mul] at hu
  exact (mul_le_mul_iff_left₀ (by norm_num : (0:ℝ) < (3/8)^2)).mp (hu.trans (by norm_num))

theorem hit (h : cool s t r R) (m : ℕ) (L : List Cipher)
    (hl : L.length < 5268) (hm : L.length ≤ m) :
    (𝔼 u, flag (Pair.records s t r reuse p R a u ∈ menu L)) ≤ (3/8) * slack m := by
  apply le_of_sq_le_sq _ (by unfold slack;positivity)
  refine (Pair.menu_le _ (menu L)).trans ?_
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show Sparse.envelope s t r R 2655 ≤ _
    from h) (sq_nonneg _))
  refine le_trans (b := Sparse.budget s t r reuse p R 2655 * slack m^2) ?_ ?_
  · rw [Sparse.budget,mul_comm ((2:ℝ)^_),←mul_assoc,mul_assoc _ (2^(_+2758):ℝ)]
    exact mul_le_mul (Pair.signed_energy _ _ _ _ _ _ _) (capacity m L hl hm) (by positivity)
      (Pair.nonneg _ _ _ _ _ _)
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact (Finset.single_le_sum (f := fun j => Sparse.budget s t r reuse j R 2655)
    (fun _ _ => Sparse.positive _ _ _ _ _ _ _) (Finset.mem_univ p)).trans
    (Finset.single_le_sum (f := fun b => ∑ j, Sparse.budget s t r b j R 2655)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => Sparse.positive _ _ _ _ _ _ _))
        (Finset.mem_univ reuse))
end Circuit.Greedy
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
