module
public import FormalProof4FHE.TFHE.PBSSparseMenu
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

def start (u : Vector) := (Scalar.sample s p u).1

def query (a : Cipher) (u : Vector) :=
  History.combine reuse (Layer.output s t r u (start s p u) R) a

def observed (a : Cipher) (A : Finset Bits) (u : Vector) :=
  bitRow (query s t r reuse p R a u) ∈ A

def window (a : Cipher) (A : Finset Bits) (w : Smooth.Space) :=
  ∃ z : ↥(signed A), CellShift.window (CellShift.location reuse a z.val) w

variable (a : Cipher) (A : Finset Bits)

theorem captured (u : Vector) (h : observed s t r reuse p R a A u) (d : CellShift.Noise) :
    window reuse a A (sample s t r (start s p) reuse R u + CellShift.spread d) :=
  ⟨⟨_,listed h⟩,CellShift.contain reuse _ a _ rfl d⟩

theorem volume_le (m : ℕ) (hc : A.card ≤ 2^m) :
    (𝔼 w, flag (window reuse a A w)) ≤ 2^(m+2758)*volume := by
  refine (Four.sum_bound (fun z : ↥(signed A) =>
    CellShift.window (CellShift.location reuse a z.val)) (fun _ =>
      CellShift.window_bound _)).trans ?_
  rw [Fintype.card_coe]
  apply mul_le_mul_of_nonneg_right _ (by unfold CellShift.volume;positivity)
  have h : (signed A).card ≤ 2^(m+2758) := by
    rw [pow_add]
    exact (signed_size A).trans (Nat.mul_le_mul_right _ hc)
  exact_mod_cast h

def budget (m : ℕ) :=
  norm2 (sample s t r (start s p) reuse R) * (2^(m+2758)*volume)

theorem positive (m : ℕ) : 0 ≤ budget s t r reuse p R m :=
  mul_nonneg (CellShift.norm_nonneg _) (by unfold CellShift.volume;positivity)

theorem local_bound (m : ℕ) (hc : A.card ≤ 2^m) :
    (𝔼 u, flag (observed s t r reuse p R a A u))^2 ≤ budget s t r reuse p R m := by
  have ht := CellShift.transfer_at (sample s t r (start s p) reuse)
    (fun R => observed s t r reuse p R a A) (fun _ => window reuse a A)
    R (captured s t r reuse p R a A)
  refine (pow_le_pow_left₀ (Finset.expect_nonneg (fun _ _ => flag_nonneg _)) ht 2).trans
    ((Smooth.cauchy _ _).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (CellShift.norm_nonneg _)
  refine le_trans ?_ (volume_le reuse a A m hc)
  apply Finset.expect_le_expect
  intro w _
  unfold flag
  split <;> norm_num
end Circuit.Sparse
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
