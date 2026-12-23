module
public import FormalProof4FHE.TFHE.PBSSparseCharge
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

theorem price550 (hl : Fiber.linked os) (hn : os.length ≤ 5517) :
    P ≤ heavy rows bits t 550 os + os.length * (1/2^41) :=
  apply_count rows bits t 550 os hl fun j => short j (by simpa)

theorem price470 (hl : Fiber.linked os) (hn : os.length ≤ 8019) :
    P ≤ heavy rows bits t 470 os + os.length * (1/2^41) :=
  apply_count rows bits t 470 os hl fun j => medium j (by simpa)

theorem all72 (hl : Fiber.linked os) (hn : os.length ≤ 2^40) :
    risk rows bits t os 72 ≤ os.length * (1/2^190 + 1/2^88) :=
  upper rows bits t 72 2514 88 os hl (fun j => long j (by simpa)) (by decide)

theorem price72 (hl : Fiber.linked os) (hn : os.length ≤ 2^40) :
    P ≤ heavy rows bits t 72 os + os.length * (1/2^41) := by
  refine transfer rows bits t 72 os ((all72 rows bits t os hl hn).trans ?_)
  exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)

def cutoff (g : ℕ) := if g ≤ 5517 then 550 else if g ≤ 8019 then 470 else 72

theorem bound (hl : Fiber.linked os) (hn : os.length ≤ 2^40) :
    P ≤ heavy rows bits t (cutoff os.length) os + os.length * (1/2^41) := by
  unfold cutoff
  split
  · exact price550 rows bits t os hl ‹_›
  split
  · exact price470 rows bits t os hl ‹_›
  exact price72 rows bits t os hl hn
end Circuit.Sparse
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
