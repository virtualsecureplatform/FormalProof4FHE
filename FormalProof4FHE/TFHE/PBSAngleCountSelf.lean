module
public import FormalProof4FHE.TFHE.PBSAngleCountExtend
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.AngleCount
open Triple.Dormant Double Fiber
open Sieve (upper later Price collision phase best)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (d : ℕ)
variable (rows : RowLaws stock) (os : List Op) (o : Op)
variable {p q r : ℕ}
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun l => Measure.real P (Set.ofPred (Tilt.failure bits t d l))
local notation "D" => Cone.distinct n os
local notation "U" => fun l => (List.length l:ℝ) * (1/2^40)

variable {m : ℕ} {b c : ℝ}

theorem phase_test (H : Hybrid.Budget d p q) (hp : 41 ≤ p) (hu : d ≤ 69)
    (hl : Fiber.linked os) (hc : cuts (best (Sieve.phase bits t d rows p q 41) n) os) :
    (F) os ≤ os.length * (1/2^40) := by
  refine extend bits t d rows os H hu hl _ ?_ hc
  intro l a
  refine Sieve.least bits t d rows l a _ (by positivity)
    (fun _ _ => Occupancy.phase_pos _ _ _ _ _ _ _ _ _) ?_
  intro y z
  rw [add_right_comm]
  exact (Occupancy.phase_step t d bits rows y z p q 41 H hp).2

theorem self (x : Fin 1 → Bool) (l : ℕ)
    (hc : cuts (best (Sieve.collision x t 42 rows 190 193 41) 0) (chain l)) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure x t 42 (chain l))) ≤ l*(1/2^40) := by
  have he := collision_test x t 42 rows _ Hybrid.budget42 (by decide) (by decide)
    (Fiber.self_linked l) hc
  simpa only [chain,List.length_replicate] using he

theorem short_self (x : Fin 1 → Bool) (l : ℕ) (hg : l ≤ 5196) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure x t 82 (chain l))) ≤ l*(1/2^40) := by
  have he := per82 x rows t _ (Fiber.self_linked l) (by rw [chain,List.length_replicate];exact hg)
  simpa only [chain,List.length_replicate] using he

end Circuit.AngleCount
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
