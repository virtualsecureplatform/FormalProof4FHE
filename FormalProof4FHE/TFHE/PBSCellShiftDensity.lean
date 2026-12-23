module
public import FormalProof4FHE.TFHE.PBSCellShiftVariable
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.CellShift
open Double Triple.Dormant Fiber
open Smooth (Space weight)
variable {α : Type} [Fintype α]

/-- Auxiliary translation used only to compare finite sums. No offset
is drawn by the ciphertext evaluator. -/
def blur (f : α → Space) (p : α × Noise) := f p.1 + spread p.2

def density (f : α → Space) := weight (blur f)
def norm2 (f : α → Space) := 𝔼 y, density f y ^ 2

theorem norm_nonneg (f : α → Space) : 0 ≤ norm2 f :=
  Finset.expect_nonneg fun _ _ => sq_nonneg _

variable (s : Setup stock) (t : Twiddles) (r : RowWords) (J : Vector → Index)

def sample (b : Bool) (R : RingTape) (u : Vector) := Folded.scale b (Smooth.sample s t r (J u) R u)

variable (b : Bool)

set_option exponentiation.threshold 18000

theorem average :
    (𝔼 R, norm2 (sample s t r J b R)) ≤
      (Fintype.card Space:ℝ) * (1/(Fintype.card Noise:ℝ) * price gridCost) := by
  apply AngleCount.bound (fun R => blur (sample s t r J b R))
  intro v e
  rw [Finset.expect_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (varying s t r (refTrial s t r v (J v)) J (test b (fun j => (e j).val))
      (fun x i => common_ref s t r x v i (J v))) (by positivity))
  simp only [Finset.mul_expect,blur]
  refine Finset.expect_le_expect fun x _ => Finset.expect_le_expect fun R _ => ?_
  exact one_offset b _ _ e

set_option exponentiation.threshold 40000 in
theorem numeric :
    (Fintype.card Space:ℝ) * (1/(Fintype.card Noise:ℝ) * price gridCost) *
      volume ≤ (867/1000) / 2^5465 := by
  rw [Smooth.space_card,show Fintype.card Noise = 22136^394 by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin];rfl]
  norm_num [price,earlier,gridCost,volume]
end Circuit.CellShift
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
