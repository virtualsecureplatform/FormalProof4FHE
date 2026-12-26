module
public import FormalProof4FHE.TFHE.PBSSparseWindow
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Sparse
open Double Triple.Dormant Transcript
open Signed (Fingerprint marks)
open CellShift (sample norm2 volume norm_nonneg)
variable (s : Setup stock) (t : Twiddles) (r : RowWords) (reuse : Bool)
variable (p : Z) (R : RingTape)
set_option exponentiation.threshold 18000

variable (m : ℕ)

theorem second : (𝔼 R, budget s t r reuse p R m) ≤ 2^m / 2^2707 := by
  rw [show (𝔼 R, budget s t r reuse p R m) =
      (𝔼 R, norm2 (sample s t r (start s p) reuse R)) * (2^(m+2758)*volume)
      from (Finset.expect_mul _ _ _).symm,mul_left_comm]
  have h := (mul_le_mul_of_nonneg_right (CellShift.average s t r (start s p) reuse)
    (by unfold CellShift.volume; positivity : 0 ≤ volume)).trans CellShift.numeric
  refine (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2^(m+2758))).trans ?_
  rw [pow_add,show (5465:ℕ)=2758+2707 from rfl,pow_add (2:ℝ) 2758]
  field_simp
  norm_num

def envelope :=
  ∑ b : Bool, ∑ j : Z, budget s t r b j R m

theorem envelope_le : (𝔼 R, envelope s t r R m) ≤ 2^m / 2^2690 := by
  simp only [envelope,Finset.expect_sum_comm]
  refine (Finset.sum_le_sum fun b _ =>
    Finset.sum_le_sum fun j _ => second s t r b j m).trans_eq ?_
  rw [show (2707:ℕ) = 17+2690 from rfl,pow_add]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Fintype.card_bool,nsmul_eq_mul]
  push_cast
  ring

def rate := Real.sqrt (envelope s t r R m)

theorem probability (a : Cipher) (A : Finset Bits) (hc : A.card ≤ 2^m) :
    (𝔼 u, flag (observed s t r reuse p R a A u)) ≤ rate s t r R m := by
  refine Real.le_sqrt_of_sq_le ((local_bound s t r reuse p R a A m hc).trans ?_)
  exact (Finset.single_le_sum (f := fun j => budget s t r reuse j R m)
    (fun j _ => positive _ _ _ _ _ _ m) (Finset.mem_univ p)).trans
    (Finset.single_le_sum (f := fun b => ∑ j, budget s t r b j R m)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => positive _ _ _ _ _ _ m))
        (Finset.mem_univ reuse))
end Circuit.Sparse
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
