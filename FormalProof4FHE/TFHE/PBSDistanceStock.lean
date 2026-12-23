module
public import FormalProof4FHE.TFHE.PBSDistanceCharge
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Distance
open Double Triple.Dormant Transcript
variable {n : ℕ} (rows : RowLaws stock) (bits : Fin (n+1) → Bool) (t : Twiddles)
variable (b m h : ℕ) (os : List Op)
open Sparse (issued risk small later earlier)
set_option exponentiation.threshold 18000

local notation "G" => List.length os
local notation "B" => cutoff G
local notation "P" => Measure.real (stockLaw rows (n+1)) (Set.ofPred (Tilt.failure bits t 72 os))

theorem certified (d : ℕ) (hd : 42 ≤ d) (hu : d ≤ 72)
    (hl : Fiber.linked os) (hn : G ≤ 2^40) (ha : fits rows bits t os) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      G * (1/2^40) :=
  (measureReal_mono (Margin.shrink bits t hd hu os)).trans (stock72 rows bits t os hl hn ha)

theorem incompatible (hl : Fiber.linked os) (hn : 8020 ≤ G)
    (hu : G < 2^40) : ¬ fits rows bits t os := by
  intro ha
  have hr := Hybrid.mean_le rows (LogLimit.shortfall t 72 bits os hn
    (δ := Logged.tolerance G 41) (by unfold Logged.tolerance; positivity))
  rw [Logged.normalized,Hybrid.mean_add,Hybrid.mean_add,Logged.normalized] at hr
  have hp := (Sparse.restrict rows bits t B 72 os).trans
    (add_le_add (on_list rows bits t os hl hu.le) ha)
  have he : (G : ℝ) + 1 ≤ 2^40 := by exact_mod_cast (show G+1 ≤ 2^40 by omega)
  unfold Logged.remainder at hp
  linarith only [allowance G,he,hr,hp,Logged.loss_bound t 72 bits rows Hybrid.budget72 os]
end Circuit.Distance
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
