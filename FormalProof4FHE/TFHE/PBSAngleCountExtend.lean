module
public import FormalProof4FHE.TFHE.PBSAngleCountCredit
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


variable (H : Hybrid.Budget d p q) (hp : 41 ≤ p) (hu : d ≤ 69)
variable (hl : Fiber.linked os)
include H hu hl

/-- A choice of three starting points for bounding the tail. The
later case can be easier when estimates near 5150 are expensive. -/
theorem extend (z : Price) (hz : upper bits t d rows z (1/2^41))
    (hx : later 5150 z os ≤ ((os.length-5150:ℕ)+10286:ℕ)*(1/2^41) ∨
          later 5176 z os ≤ ((os.length-5176:ℕ)+9784:ℕ)*(1/2^41) ∨
          later 5196 z os ≤ ((os.length-5196:ℕ)+308:ℕ)*(1/2^41)) :
    (F) os ≤ os.length * (1/2^40) := by
  rcases hx with hx|hx|hx
  · refine apply_cut bits t d rows os z H.low hu hl hz (m := 5150) (a := 7) (by decide)
      (by decide) ?_ hx
    intro l ht hs
    refine (measureReal_mono (Margin.shrink bits t H.low hu l)).trans
      ((credit bits rows t _ ht hs).trans_eq ?_)
    norm_num
  · refine apply_cut bits t d rows os z H.low hu hl hz (m := 5176) (a := 284) (by decide)
      (by decide) ?_ hx
    intro l ht hs
    refine (measureReal_mono (Margin.shrink bits t H.low hu l)).trans
      ((old_limit bits rows t _ ht hs).trans_eq ?_)
    norm_num
  · refine apply_cut bits t d rows os z H.low hu hl hz (m := 5196) (a := 5042) (by decide)
      (by decide) ?_ hx
    intro l ht hs
    refine (measureReal_mono (Margin.shrink bits t H.low hu l)).trans
      ((high bits rows t _ ht hs).trans_eq ?_)
    norm_num

def cuts (z : Price) (l : List Op) :=
  later 5150 z l ≤ ((l.length-5150:ℕ)+10286:ℕ)*(1/2^41) ∨
  later 5176 z l ≤ ((l.length-5176:ℕ)+9784:ℕ)*(1/2^41) ∨
  later 5196 z l ≤ ((l.length-5196:ℕ)+308:ℕ)*(1/2^41)

include hp
theorem collision_test (hc : cuts (best (collision bits t d rows p q 41) n) os) :
    (F) os ≤ os.length * (1/2^40) := by
  refine extend bits t d rows os H hu hl _ ?_ hc
  intro l a
  exact Sieve.least bits t d rows l a _ (by positivity)
    (fun l a => (Occupancy.phase_pos t d bits rows l a p q 41).trans
      (Occupancy.phase_expense _ _ _ _ _ _ _ _ _ H.low))
    (Sieve.expense bits t d rows H hp)

end Circuit.AngleCount
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
