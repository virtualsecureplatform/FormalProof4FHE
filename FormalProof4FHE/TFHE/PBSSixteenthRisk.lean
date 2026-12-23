module
public import FormalProof4FHE.TFHE.PBSSixteenthRemove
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

def risk := Hybrid.mean rows fun a : Hybrid.Base n =>
  let C := Sparse.issued t a.1 (Hybrid.input bits a) os.reverse
  𝔼 u, flag (RelationBands.good (C u) ∧ heavy (C u))

theorem excluded (hh : ∀ o ∈ os, o = op) (hn : G ≤ 5517) :
    Letters.chance t os.reverse rows bits (menu os.reverse.length) ≤
      1/2^69 + 1/2^260 := by
  have hb : ∀ o ∈ os.reverse, o = op := fun o ho => hh o (List.mem_reverse.mp ho)
  refine (OctSum.all t os.reverse rows bits hb (menu os.reverse.length)
    (fun _ h => (Finset.mem_filter.mp h).2)).trans (add_le_add le_rfl ?_)
  have hc : ((menu os.reverse.length).card:ℝ) ≤ 2^10990 := by
    exact_mod_cast card (n := os.reverse.length) (by simpa)
  exact (mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ) ≤ 1/2^11250)).trans
    (by norm_num)

theorem cover (hh : ∀ o ∈ os, o = op) (hn : G ≤ 5517) :
    RelationBands.linkedRisk rows bits t os ≤ (1/2^69 + 1/2^260) + risk rows bits t os := by
  refine le_trans ?_ (add_le_add (excluded rows bits t os hh hn) le_rfl)
  unfold RelationBands.linkedRisk Letters.chance risk
  rw [←Hybrid.mean_add]
  refine Hybrid.mean_le rows fun a => ?_
  rw [←Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun u _ => flag_union fun h => covered _ (by simpa) h.1 h.2
end Circuit.Sixteenth
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
