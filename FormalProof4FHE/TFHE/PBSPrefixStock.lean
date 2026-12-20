module
public import FormalProof4FHE.TFHE.PBSPrefixFed
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Prefix
open Double Triple.Dormant Transcript
variable {n : ℕ} (rows : RowLaws stock) (bits : Fin (n+1) → Bool) (t : Twiddles)
variable (b m h : ℕ) (os : List Op)
open Sparse (issued risk small later earlier)
set_option exponentiation.threshold 18000

def riskPrefix := Hybrid.mean rows fun a : Hybrid.Base n =>
  𝔼 u, flag (lost (issued t a.1 (Hybrid.input bits a) os.reverse u))

theorem loss (hl : Fiber.linked os) :
    riskPrefix rows bits t os ≤ os.length * (1/2^43) := by
  have hr := Hybrid.mean_le rows (fun a : Hybrid.Base n =>
    run t a.1 (Hybrid.input bits a) os.reverse (by simpa))
  rw [Hybrid.mean_mul] at hr
  refine hr.trans ?_
  rw [List.length_reverse]
  exact mul_le_mul_of_nonneg_left (Sparse.mean_rate (n:=n) rows t 2604 43 (by decide))
    (by positivity)

theorem extend {k : Response.Fixed} {v : Hybrid.Bits} {f : Hybrid.Registers}
    (d : ℕ) (u : Fin os.length → Vector)
    (ha : Logged.safe t d k v f os (Logged.sample t k f os u))
    (hl : ¬ lost (issued t k f os u)) : full (issued t k f os u) 5145 := by
  intro j hj
  by_cases hz : j.val = 0
  · refine first _ _ hz ?_
    cases os with
    | nil => exact Fin.elim0 j
    | cons o os =>
      rw [show j = 0 from Fin.ext hz,Sparse.head]
      rw [Logged.safe] at ha
      exact ha.1.1
  exact not_not.mp fun h => hl ⟨j,hz,hj,h⟩
end Circuit.Prefix
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
