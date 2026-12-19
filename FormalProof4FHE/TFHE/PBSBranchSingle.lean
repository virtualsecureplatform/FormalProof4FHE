module
public import FormalProof4FHE.TFHE.PBSBranchPaths
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Branch
open Double Triple.Dormant Fiber Slide

set_option exponentiation.threshold 8192
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock) (t : Twiddles)

theorem total_min (n : ℕ) (os : List Op) : os.length * 84 ≤ total (score n) os := by
  induction os with
  | nil => exact le_rfl
  | cons o os ih =>
    rw [List.length_cons,Nat.succ_mul,total]
    apply Nat.add_le_add ih
    rw [charge]
    split
    · exact lower _ _ _
    decide

theorem single (os : List Op) (h : accepts n os) (hc : total (score n) os ≤ 959) :
    (stockLaw rows (n+1)).real (Set.ofPred (Radius.outputFailure bits t os)) ≤ 1/2^40 := by
  have hl : (total (score n) os:ℝ) ≤ 959 := by exact_mod_cast hc
  have hh : (os.length:ℝ) * 84 ≤ total (score n) os := by exact_mod_cast total_min n os
  refine (measureReal_mono fun v hv => Radius.output_missed bits t _ v hv).trans
    ((certified bits rows t _ scored 4095 (by decide) _ h).trans ?_)
  rw [price]
  linarith

theorem compact_single (os : List Op) (h : accepts n (Cone.distinct n os))
    (hc : total (score n) (Cone.distinct n os) ≤ 959) :
    (stockLaw rows (n+1)).real (Set.ofPred (Radius.outputFailure bits t os)) ≤ 1/2^40 :=
  (measureReal_mono fun v hv => Radius.compact bits t v _ hv).trans (single bits rows t _ h hc)

theorem no_residual (os : List Op) (h : accepts n os) :
    Set.ofPred (residual bits t (score n) os) = ∅ :=
  Set.eq_empty_of_forall_notMem fun v hv => closed bits t _ 4095 (by decide) os h v hv.2

end Circuit.Branch
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
