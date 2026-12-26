module
public import FormalProof4FHE.TFHE.PBSQuarterRisk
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

/-- The exceptional contributions are signed. Each term is a finite
difference over the selected accurate records on the original key. -/
def balance := Hybrid.mean rows fun a : Hybrid.Base n =>
  delta t 72 a.1 (Hybrid.source bits) (Hybrid.input bits a) os

theorem paidRisk (hl : Fiber.linked os) (hn : G ≤ 5517) :
    P ≤ G * (1/2^42) + (G * (1/2^43) + G * (1/2^190 + 1/2^44)) +
      1/2^47 + balance rows bits t os := by
  rw [Hybrid.experiment t 72 bits rows Hybrid.budget72.low os]
  unfold Hybrid.tailMean
  simp only [Hybrid.tailRisk,Hybrid.weight,logic]
  refine (Hybrid.mean_le rows (fun a : Hybrid.Base n =>
    point t 72 a.1 (Hybrid.source bits) (Hybrid.input bits a) os hn)).trans ?_
  rw [Hybrid.mean_add,Hybrid.mean_add,Hybrid.mean_add,Hybrid.mean_add,Logged.normalized]
  have hs := Distance.on_list rows bits t os hl (by omega)
  rw [show Distance.cutoff G = 922 by simp [Distance.cutoff,hn]] at hs
  exact add_le_add (add_le_add (add_le_add (Logged.loss_bound t 72 bits rows Hybrid.budget72 os)
    (add_le_add (Prefix.loss rows bits t os hl) hs)) le_rfl) le_rfl

theorem bound72 (hl : Fiber.linked os) (hn : G ≤ 5517) (hg : 0 < G) :
    P ≤ G * (1/2^41) + balance rows bits t os := by
  refine (paidRisk rows bits t os hl hn).trans (add_le_add ?_ le_rfl)
  have he : (1:ℝ) ≤ G := by exact_mod_cast hg
  linarith only [he]
end Circuit.Quarter
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
