module
public import FormalProof4FHE.TFHE.PBSParityWalkHeavy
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
variable {n : ℕ} (rows : RowLaws stock) (bits : Fin (n+1) → Bool) (t : Twiddles)
variable (os : List Op)
open Sparse (issued)
set_option exponentiation.threshold 18000
local notation "G" => os.length
local notation "op" => ((0,0) : Op)
local notation "L" => os.reverse
local notation "H" => menu (List.length L) (cutoff (List.length L))

def fine := Hybrid.mean rows fun a : Hybrid.Base n =>
  let C := issued t a.1 (Hybrid.input bits a) L
  𝔼 u, flag (¬lost (C u) ∧ Sixteenth.heavy (C u))

theorem restrict_fine (hh : ∀ o ∈ os, o = op) (hn : G ≤ 5517) :
    openRisk rows bits t os ≤ (1/2^69 + 1/2^260) + fine rows bits t os := by
  refine le_trans ?_ (add_le_add (Sixteenth.excluded rows bits t os hh hn) le_rfl)
  unfold openRisk Letters.chance fine
  rw [←Hybrid.mean_add]
  refine Hybrid.mean_le rows fun _ => ?_
  rw [←Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun _ _ => flag_union fun h => ?_
  exact (Sixteenth.covered _ (by simpa) (good _ (by simpa) h.1) h.2).imp_right
    fun hx => ⟨h.1,hx.2⟩

theorem probability (d : ℕ) {p q : ℕ} (Hq : Hybrid.Budget d p q)
    (g : ℕ) (hg : 5325 ≤ g) (hn : g ≤ 5517) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d (chain g))) ≤
      fine rows bits t (chain g) + g * (1/2^p) + 232/2^40 := by
  have he := restrict_fine rows bits t (chain g)
    (fun _ ho => (List.mem_replicate.mp ho).2) (by simpa [chain])
  linarith only [he,any_length rows bits t d Hq g hg (by omega)]
end Circuit.ParityWalk
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
