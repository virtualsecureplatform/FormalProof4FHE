module
public import FormalProof4FHE.TFHE.PBSLoggedPayment
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Logged
open Triple.Dormant Hybrid Transcript
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)

/-- The tolerance is an absolute deficit on each fixed record
for one column. The record count cancels exactly. -/
def tolerance (m p : ℕ) : ℝ := m / (2^(p+11) * 4096^m)

theorem charge (m p : ℕ) :
    m * (1/(2:ℝ)^(p+1)) + 630 * (4096^m * tolerance m p) ≤ m * (1/2^p) := by
  unfold tolerance
  rw [pow_succ,pow_add]
  field_simp
  norm_num
  linarith [Nat.cast_nonneg (α := ℝ) m]

variable (os : List Op)
local notation "M" => List.length (Cone.distinct n os)
local notation "P" => Measure.real (stockLaw rows (n+1)) (Set.ofPred (Tilt.failure bits t d os))

def unpaid (p : ℕ) :=
  remainder t d bits rows (Cone.distinct n os) (tolerance M p)

theorem compact {p q : ℕ} (H : Hybrid.Budget d (p+1) q) :
    P ≤ unpaid t d bits rows os p + M * (1/2^p) := by
  refine (measureReal_mono (Profile.compact bits t H.low os)).trans
    ((arbitrary t d bits rows H _ (δ := tolerance M p) (by unfold tolerance;positivity)).trans ?_)
  rw [add_comm (_ * (1 / _)),add_assoc]
  exact add_le_add le_rfl (charge _ _)

theorem sufficient {p q : ℕ} (H : Hybrid.Budget d (p+1) q)
    (h : unpaid t d bits rows os p ≤ M * (1/2^40 - 1/2^p)) :
    P ≤ M * (1/2^40) := by
  refine (compact t d bits rows os H).trans ((add_le_add h le_rfl).trans_eq ?_)
  ring
end Circuit.Logged
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
