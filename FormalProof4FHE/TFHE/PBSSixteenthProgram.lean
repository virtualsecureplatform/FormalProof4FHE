module
public import FormalProof4FHE.TFHE.PBSSixteenthRisk
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Sixteenth
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Quarter (low gain scale)
variable {n : ℕ}
set_option exponentiation.threshold 18000

variable (rows : RowLaws stock) (bits : Fin (n+1) → Bool) (t : Twiddles) (os : List Op)
local notation "G" => List.length os
local notation "op" => ((0,0) : Op)
local notation "P" => Measure.real (stockLaw rows (n+1)) (Set.ofPred (Tilt.failure bits t 72 os))

theorem program (d : ℕ) {p q : ℕ} (H : Hybrid.Budget d p q)
    (hl : Fiber.linked os) (hh : ∀ o ∈ os, o = op) (hg : 5325 ≤ G) (hn : G ≤ 5517) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      risk rows bits t os + G * (1/2^p + 1/2^44) + 232/2^40 := by
  linarith only [RelationBands.linked rows bits t os d H hl hg hn,
    cover rows bits t os hh hn]

theorem probability (d : ℕ) {p q : ℕ} (H : Hybrid.Budget d p q)
    (g : ℕ) (hg : 5325 ≤ g) (hn : g ≤ 5517) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d (chain g))) ≤
      risk rows bits t (chain g) + g * (1/2^p + 1/2^44) + 232/2^40 := by
  have he : ∀ o ∈ chain g, o = op := by
    intro o ho
    exact (List.mem_replicate.mp ho).2
  simpa only [chain,List.length_replicate] using
    program rows bits t (chain g) d H (Fiber.self_linked g) he
      (by simpa [chain]) (by simpa [chain])
end Circuit.Sixteenth
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
