module
public import FormalProof4FHE.TFHE.PBSSparseWeight
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Sparse
open Double Triple.Dormant Transcript
variable {n : ℕ} (rows : RowLaws stock) (bits : Fin (n+1) → Bool) (t : Twiddles)
variable (bs : List Op) (b m h : ℕ)
set_option exponentiation.threshold 18000

variable (os : List Op)
local notation "P" => Measure.real (stockLaw rows (n+1)) (Set.ofPred (Tilt.failure bits t 72 os))

theorem allowance (g : ℕ) :
    g * (1/(2:ℝ)^42) + g * (1/2^190 + 1/2^55) +
      630*(4096^g*Logged.tolerance g 41) ≤ g * (1/2^41) := by
  rw [Logged.tolerance]
  field_simp
  norm_num
  linarith [Nat.cast_nonneg (α := ℝ) g]

theorem transfer (hr : risk rows bits t os b ≤ os.length * (1/2^190 + 1/2^55)) :
    P ≤ heavy rows bits t b os + os.length * (1/2^41) := by
  have ha := Logged.arbitrary t 72 bits rows Hybrid.budget72 os
    (δ := Logged.tolerance os.length 41) (by unfold Logged.tolerance;positivity)
  refine ha.trans ?_
  have hp := (restrict rows bits t b 72 os).trans (add_le_add hr le_rfl)
  linarith only [hp,allowance os.length]

theorem apply_count (hl : Fiber.linked os)
    (hc : ∀ j : Fin os.reverse.length, (earlier j b).card ≤ 2^2580) :
    P ≤ heavy rows bits t b os + os.length * (1/2^41) :=
  transfer rows bits t b os (upper rows bits t b 2580 55 os hl hc (by decide))
end Circuit.Sparse
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
