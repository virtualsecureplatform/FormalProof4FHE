module
public import FormalProof4FHE.TFHE.PBSPriorityMenu
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Priority
open Double Triple.Dormant Fiber
open Signed (marksAt onList Fingerprint)
open AngleCount (discount)
set_option exponentiation.threshold 18000
variable (s : Setup stock) (t : Twiddles) (r : RowWords) (reuse : Bool)

open Folded

/-- All terms are evaluated on the very same ring tape. The bound
does not depend on the target list or on the other operand. -/
def energy (b : ℝ) (R : RingTape) : ℝ :=
  2048 * ∑ j, norm2 (sample s t r j reuse R) * (b * Folded.volume)

def rate (b : ℝ) (R : RingTape) := Real.sqrt (energy s t r reuse b R)

theorem energy_nonneg {b : ℝ} (hb : 0 ≤ b) (R : RingTape) :
    0 ≤ energy s t r reuse b R :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg
    (fun _ _ => mul_nonneg (Folded.norm_nonneg _) (mul_nonneg hb (by unfold Folded.volume;positivity))))

variable {b : ℝ} (a : RingTape → Cipher) (T : RingTape → Fin ⌊b⌋₊ → Fingerprint)
  (R : RingTape)

theorem cell (hb : 0 ≤ b) (j : Fin 2048) :
    (𝔼 u, flag (∃ i, marksAt s t r reuse a j R u = T R i)) ^ 2 ≤
      norm2 (sample s t r j reuse R) * (b * Folded.volume) := by
  let P := fun R u => ∃ i, marksAt s t r reuse a j R u = T R i
  let Q := fun R y => ∃ i, window (location reuse (a R) (T R i)) y
  have he (u) (h : P R u) (d) : Q R (sample s t r j reuse R u + spread d) := by
    obtain ⟨i,hi⟩ := h
    exact ⟨i,contain reuse _ _ _ hi d⟩
  refine le_trans (pow_le_pow_left₀ (Finset.expect_nonneg (fun _ _ => flag_nonneg _))
    (transfer_at (sample s t r j reuse) P Q R he) 2) ?_
  refine (Smooth.cauchy _ _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Folded.norm_nonneg _)
  have hf : (𝔼 y, flag (Q R y)) ≤ (Fintype.card (Fin ⌊b⌋₊):ℝ) * Folded.volume :=
    Four.sum_bound _ (fun i => window_bound _)
  rw [Fintype.card_fin] at hf
  refine le_trans ?_ (hf.trans (mul_le_mul_of_nonneg_right (Nat.floor_le hb)
    (by unfold Folded.volume;positivity)))
  apply Finset.expect_le_expect
  intro y _
  unfold flag
  split <;> norm_num

theorem angle_sum (f : Fin 2048 → ℝ) :
    (∑ k, f k)^2 ≤ 2048 * ∑ k, (f k)^2 := by
  simpa only [one_pow,one_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,Nat.cast_ofNat] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ)) f

theorem local_rate (hb : 0 ≤ b) :
    (𝔼 u, flag (onList s t r reuse a T R u)) ≤ rate s t r reuse b R := by
  refine le_trans (b := 𝔼 u, ∑ k, flag (∃ i, marksAt s t r reuse a k R u = T R i)) ?_ ?_
  · exact Finset.expect_le_expect fun _ _ => union_flags _
  rw [Finset.expect_sum_comm]
  apply Real.le_sqrt_of_sq_le
  refine (angle_sum _).trans ?_
  rw [energy]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => cell s t r reuse a T R hb j))
    (by norm_num)
end Circuit.Priority
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
