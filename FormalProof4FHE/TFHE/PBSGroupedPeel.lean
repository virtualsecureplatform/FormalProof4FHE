module
public import FormalProof4FHE.TFHE.PBSGroupedCharge
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Grouped
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
set_option exponentiation.threshold 4096
variable {ρ : Type} [Fintype ρ] [Nonempty ρ] (v : Exposure.Trace ρ) (s : Finset Op) (a : ℕ)

def cost (s : Finset Op) := 𝔼 R, 𝔼 z, flag (event v s R z)

theorem peel {k : ℕ} (hs : orderedEdges s) (hl : lastAt s a) (hv : ready v s)
    (hu : s.card + (high s a).card ≤ 2*k) (hc : s.card ≤ k+678) :
    cost v s ≤ cost v (low s a) + 2^k/2^637 := by
  let t := high s a
  have hd := partition s a hl
  have h : t.card + (k-t.card) = k := by unfold t;omega
  have hp := charge v s a (h := k-t.card) hs hv (by unfold t;omega) (by unfold t;omega)
  rw [show (high s a).card + _ = k from h] at hp
  refine le_trans ?_ (add_le_add (le_refl (cost v (low s a))) hp)
  unfold cost
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun R _ => ?_
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun z _ => ?_
  by_cases he : event v s R z
  · rw [flag_true he]
    rcases split s a v hl R z he with hl|hr
    · rw [flag_true hl]
      exact le_add_of_nonneg_right (flag_nonneg _)
    rw [flag_true hr]
    exact le_add_of_nonneg_left (flag_nonneg _)
  rw [flag_false he]
  exact add_nonneg (flag_nonneg _) (flag_nonneg _)
end Circuit.Grouped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
