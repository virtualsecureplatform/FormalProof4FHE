module
public import FormalProof4FHE.TFHE.PBSParityWalkRemove
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.ParityWalk
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Quarter (low gain scale)
variable {n : ℕ}
set_option exponentiation.threshold 18000

variable (rows : RowLaws stock) (bits : Fin (n+1) → Bool) (t : Twiddles) (os : List Op)
local notation "G" => List.length os
local notation "op" => ((0,0) : Op)
local notation "P" => Measure.real (stockLaw rows (n+1)) (Set.ofPred (Tilt.failure bits t 72 os))

def fits (g d : ℕ) := 5325 ≤ g → fine rows bits t (chain g) ≤
  g * (if d ≤ 69 then 61/2^46 else 45/2^46)

theorem certified (d : ℕ) (hd : 42 ≤ d) (hu : d ≤ 72)
    (g : ℕ) (hn : g ≤ 5517) (ha : fits rows bits t g d) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d (chain g))) ≤
      g * (1/2^40) := by
  by_cases h : g ≤ 5324
  · have hh := Cascade.per83 bits rows t (chain g) (Fiber.self_linked g) (by simpa [chain])
    rw [show (chain g).length = g by simp [chain]] at hh
    exact (measureReal_mono (Margin.shrink bits t hd (by omega : d ≤ 83) (chain g))).trans hh
  have hg : 5325 ≤ g := by omega
  have he : (5325:ℝ) ≤ g := by exact_mod_cast hg
  have hh := ha hg
  by_cases hz : d ≤ 69
  · rw [ite_eq_left hz] at hh
    refine (measureReal_mono (Margin.shrink bits t hd hz (chain g))).trans
      ((probability rows bits t 69 Hybrid.budget69 g hg hn).trans ?_)
    linarith only [he,hh]
  rw [ite_eq_right hz] at hh
  refine (measureReal_mono (Margin.shrink bits t hd hu (chain g))).trans
    ((probability rows bits t 72 Hybrid.budget72 g hg hn).trans ?_)
  linarith only [he,hh]
end Circuit.ParityWalk
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
