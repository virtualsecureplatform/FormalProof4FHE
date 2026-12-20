module
public import FormalProof4FHE.TFHE.PBSSparseStock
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

/-- The obstruction at long records persists after sparse modes are
removed. This concerns this particular comparison, not gate failures. -/
theorem incompatible (hl : Fiber.linked os) (hn : 8020 ≤ os.length)
    (hu : os.length < 2^40) : ¬ fits rows bits t os := by
  intro ha
  rw [fits,cutoff,ite_eq_right (by omega),ite_eq_right (by omega)] at ha
  have hr := Hybrid.mean_le rows (LogLimit.shortfall t 72 bits os hn
    (δ := Logged.tolerance os.length 41) (by unfold Logged.tolerance; positivity))
  rw [Logged.normalized,Hybrid.mean_add,Hybrid.mean_add,Logged.normalized] at hr
  have hs : risk rows bits t os 72 ≤ os.length * (1/2^190 + 1/2^55) :=
    (all72 rows bits t os hl hu.le).trans
      (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))
  have hp := (restrict rows bits t 72 72 os).trans (add_le_add hs ha)
  have he : (os.length : ℝ) + 1 ≤ 2^40 := by exact_mod_cast (show os.length+1 ≤ 2^40 by omega)
  unfold Logged.remainder at hp
  linarith only [allowance os.length,he,hr,hp,Logged.loss_bound t 72 bits rows Hybrid.budget72 os]
end Circuit.Sparse
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
