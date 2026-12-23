module
public import FormalProof4FHE.TFHE.PBSLogLimitShortfall
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.LogLimit
open Triple.Dormant Transcript
variable (t : Twiddles) (d : ℕ) {n : ℕ} (bits : Fin (n+1) → Bool)
variable (rows : RowLaws stock) (os : List Op)
open Logged (loss missing)

set_option exponentiation.threshold 2048
variable {p q : ℕ}
local notation "M" => List.length (Cone.distinct n os)

theorem cover_limit (H : Hybrid.Budget d (p+1) q) (hn : 8020 ≤ os.length) :
    1 ≤ os.length * (1/2^p) +
      Logged.remainder t d bits rows os (Logged.tolerance os.length p) + 1/2^1380 := by
  let δ := Logged.tolerance os.length p
  have hu := Hybrid.mean_le rows (shortfall t d bits os hn (δ := δ)
    (by unfold δ Logged.tolerance; positivity))
  rw [Logged.normalized,Hybrid.mean_add,Hybrid.mean_add,Logged.normalized] at hu
  have hm := Logged.loss_bound t d bits rows H os
  have hc := Logged.charge os.length p
  unfold Logged.remainder
  unfold δ at hu
  linarith only [hm,hc,hu]

/-- No certificate based on this whole-record lower comparison can
fit the proposed charge at these lengths. This does not bound the
NAND failure probability from below. -/
theorem incompatible (H : Hybrid.Budget d (p+1) q)
    (hn : 8020 ≤ M) (hu : M < 2^40) :
    ¬ Logged.unpaid t d bits rows os p ≤ M * (1/2^40 - 1/2^p) := by
  have hl := cover_limit t d bits rows (Cone.distinct n os) H hn
  intro ha
  unfold Logged.unpaid at ha
  have he : (M : ℝ) + 1 ≤ 2^40 := by exact_mod_cast (show M+1 ≤ 2^40 by omega)
  linarith only [hl,ha,he]
end Circuit.LogLimit
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
