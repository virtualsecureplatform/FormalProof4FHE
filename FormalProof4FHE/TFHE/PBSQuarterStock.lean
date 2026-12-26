module
public import FormalProof4FHE.TFHE.PBSQuarterTotal
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Quarter
open Double Triple.Dormant Transcript Harmonic
variable {n : ℕ} (rows : RowLaws stock) (bits : Fin (n+1) → Bool) (t : Twiddles)
variable (b m h : ℕ) (os : List Op)
open Sparse (issued risk small later earlier)
set_option exponentiation.threshold 18000

local notation "G" => List.length os
local notation "P" => Measure.real (stockLaw rows (n+1)) (Set.ofPred (Tilt.failure bits t 72 os))

def fits := balance rows bits t os ≤ G * (1/2^41)

theorem stock72 (hl : Fiber.linked os) (hn : G ≤ 5517) (ha : fits rows bits t os) :
    P ≤ G * (1/2^40) := by
  rcases Nat.eq_zero_or_pos G with hg|hg
  · rw [List.length_eq_zero_iff.mp hg]
    have he : Set.ofPred (Tilt.failure bits t 72 []) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h => by
        obtain ⟨j,hj,_⟩ := h
        exact (Nat.not_lt_zero j) hj
    simp [he]
  refine (bound72 rows bits t os hl hn hg).trans ((add_le_add le_rfl ha).trans_eq ?_)
  ring

theorem certified (d : ℕ) (hd : 42 ≤ d) (hu : d ≤ 72)
    (hl : Fiber.linked os) (hn : G ≤ 5517) (ha : fits rows bits t os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      G * (1/2^40) :=
  (measureReal_mono (Margin.shrink bits t hd hu os)).trans (stock72 rows bits t os hl hn ha)
end Circuit.Quarter
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
