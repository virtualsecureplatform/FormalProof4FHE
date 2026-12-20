module
public import FormalProof4FHE.TFHE.PBSRelationBandsLinked
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.RelationBands
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
variable {n : ℕ} (rows : RowLaws stock) (bits : Fin (n+1) → Bool) (t : Twiddles)
variable (os : List Op)
open Sparse (issued)
set_option exponentiation.threshold 18000
local notation "G" => os.length

def fits (d : ℕ) := 5325 ≤ G → linkedRisk rows bits t os ≤
  G * (if d ≤ 69 then 7/2^43 else 5/2^43)

theorem certified (d : ℕ) (hd : 42 ≤ d) (hu : d ≤ 72)
    (hl : Fiber.linked os) (hn : G ≤ 5517) (ha : fits rows bits t os d) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      G * (1/2^40) := by
  by_cases h : G ≤ 5324
  · exact (measureReal_mono (Margin.shrink bits t hd (by omega : d ≤ 83) os)).trans
      (Cascade.per83 bits rows t os hl h)
  have hg : 5325 ≤ G := by omega
  have he : (5325:ℝ) ≤ G := by exact_mod_cast hg
  have hh := ha hg
  by_cases hz : d ≤ 69
  · rw [ite_eq_left hz] at hh
    refine (measureReal_mono (Margin.shrink bits t hd hz os)).trans
      ((linked rows bits t os 69 Hybrid.budget69 hl hg hn).trans ?_)
    linarith only [he,hh]
  rw [ite_eq_right hz] at hh
  refine (measureReal_mono (Margin.shrink bits t hd hu os)).trans
    ((linked rows bits t os 72 Hybrid.budget72 hl hg hn).trans ?_)
  linarith only [he,hh]
end Circuit.RelationBands
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
