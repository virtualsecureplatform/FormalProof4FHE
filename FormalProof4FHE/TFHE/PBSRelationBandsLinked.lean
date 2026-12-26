module
public import FormalProof4FHE.TFHE.PBSRelationBandsRows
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

def linkedRisk := Hybrid.mean rows fun a : Hybrid.Base n =>
  let J := issued t a.1 (Hybrid.input bits a) os.reverse
  𝔼 u, flag (good (J u) ∧ heavy (J u))

theorem losses :
    risk rows bits t os ≤ Greedy.loss rows bits t os + Sparse.risk rows bits t os 922 +
      linkedRisk rows bits t os := by
  unfold risk Greedy.loss Sparse.risk linkedRisk
  rw [←Hybrid.mean_add,←Hybrid.mean_add]
  refine Hybrid.mean_le rows fun _ => ?_
  rw [←Finset.expect_add_distrib,←Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun _ _ => le_trans ?_ (add_le_add (flag_union id) le_rfl)
  exact flag_union fun h => or_iff_not_imp_left.mpr fun he => ⟨not_or.mp he,h⟩

theorem split (hl : Fiber.linked os) (hg : 5325 ≤ G) (hn : G ≤ 5517) :
    risk rows bits t os ≤ 230/2^40 + (1/2^5516 + G * (1/2^44)) + linkedRisk rows bits t os := by
  have hh := Distance.prices rows bits t os hl (by omega)
  rw [show Distance.cutoff G = 922 by simp [Distance.cutoff,hn]] at hh
  exact (losses rows bits t os).trans (add_le_add (add_le_add
    (Greedy.rank rows bits t os hl hg) hh) le_rfl)

theorem linked (d : ℕ) {p q : ℕ} (H : Hybrid.Budget d p q)
    (hl : Fiber.linked os) (hg : 5325 ≤ G) (hn : G ≤ 5517) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      linkedRisk rows bits t os + G * (1/2^p + 1/2^44) + 231/2^40 := by
  linarith only [arbitrary rows bits t os d H,split rows bits t os hl hg hn]
end Circuit.RelationBands
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
