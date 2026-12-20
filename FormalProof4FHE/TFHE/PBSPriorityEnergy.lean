module
public import FormalProof4FHE.TFHE.PBSCellShiftTransfer
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Priority
open Double Triple.Dormant Fiber
open Signed (marksAt Fingerprint)
set_option exponentiation.threshold 18000
variable (s : Setup stock) (t : Twiddles) (r : RowWords) (reuse : Bool)

open CellShift

/-- All terms are evaluated on the very same ring tape. The bound
does not depend on the target list or on the other operand. -/
def energy (b : ℝ) (R : RingTape) : ℝ :=
  2 * ∑ j, norm2 (sample s t r (CellShift.index s j) reuse R) * (b * CellShift.volume)

def rate (b : ℝ) (R : RingTape) := Real.sqrt (energy s t r reuse b R)

theorem energy_nonneg {b : ℝ} (hb : 0 ≤ b) (R : RingTape) :
    0 ≤ energy s t r reuse b R :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg
    (fun _ _ => mul_nonneg (CellShift.norm_nonneg _) (mul_nonneg hb (by unfold CellShift.volume;positivity))))

variable {b : ℝ} (a : RingTape → Cipher) (T : RingTape → Fin ⌊b⌋₊ → Fingerprint)
  (R : RingTape)

def hit (j : Fin 2048) (u : Vector) := ∃ i,
  marksAt s t r reuse a (CellShift.index s j u) R u = T R i

theorem cell (hb : 0 ≤ b) (j : Fin 2048) :
    (𝔼 u, flag (hit s t r reuse a T R j u)) ^ 2 ≤
      norm2 (sample s t r (CellShift.index s j) reuse R) * (b * CellShift.volume) := by
  let P := fun R u => ∃ i, marksAt s t r reuse a (CellShift.index s j u) R u = T R i
  let Q := fun R y => ∃ i, window (location reuse (a R) (T R i)) y
  have he (u) (h : P R u) (d) : Q R (sample s t r (CellShift.index s j) reuse R u + spread d) := by
    obtain ⟨i,hi⟩ := h
    exact ⟨i,contain reuse _ _ _ hi d⟩
  refine le_trans (pow_le_pow_left₀ (Finset.expect_nonneg (fun _ _ => flag_nonneg _))
    (transfer_at (sample s t r (CellShift.index s j) reuse) P Q R he) 2) ?_
  refine (Smooth.cauchy _ _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (CellShift.norm_nonneg _)
  have hf : (𝔼 y, flag (Q R y)) ≤ (Fintype.card (Fin ⌊b⌋₊):ℝ) * CellShift.volume :=
    Four.sum_bound _ (fun i => window_bound _)
  rw [Fintype.card_fin] at hf
  refine le_trans ?_ (hf.trans (mul_le_mul_of_nonneg_right (Nat.floor_le hb)
    (by unfold CellShift.volume;positivity)))
  apply Finset.expect_le_expect
  intro y _
  unfold flag
  split <;> norm_num

theorem angle_sum (f : Fin 2048 → ℝ) (j : Fin 2048) :
    (f j + f (j-1))^2 ≤ 2 * ∑ k, (f k)^2 := by
  have hn : j ≠ j-1 := fun h => (show (1:Fin 2048) ≠ 0 by decide)
    ((sub_eq_self.mp h.symm))
  have ht := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({j,j-1} : Finset (Fin 2048))) (fun k _ _ => sq_nonneg (f k))
  rw [Finset.sum_pair hn] at ht
  nlinarith only [sq_nonneg (f j - f (j-1)),ht]

theorem local_rate (hb : 0 ≤ b) (j : Fin 2048) :
    (𝔼 u, flag (hit s t r reuse a T R j u ∨ hit s t r reuse a T R (j-1) u)) ≤
      rate s t r reuse b R := by
  let f := fun k => 𝔼 u, flag (hit s t r reuse a T R k u)
  refine le_trans (b := f j + f (j-1)) ?_ ?_
  · unfold f
    rw [← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun _ _ => flag_union id
  apply Real.le_sqrt_of_sq_le
  refine (angle_sum f j).trans ?_
  rw [energy]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => cell s t r reuse a T R hb j))
    (by norm_num)
end Circuit.Priority
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
