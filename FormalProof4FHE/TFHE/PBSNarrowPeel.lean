module
public import FormalProof4FHE.TFHE.PBSNarrowCharge
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Narrow
open Double Triple.Dormant Fiber Smooth
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Grouped (high low cost event uses)
set_option exponentiation.threshold 4096
variable {ρ : Type} [Fintype ρ] [Nonempty ρ] (v : Exposure.Trace ρ)
  (s : Finset Op) (a i : ℕ)

theorem peel {k : ℕ} (hs : orderedEdges s) (hl : lastAt s a) (hv : prepared v s)
    (ht : 54 ≤ i) (hu : s.card + (high s a).card + 2*i + 2*k ≤ 2697) :
    Grouped.cost v s ≤ Grouped.cost v (Grouped.low s a) +
      ((high s a).card * (2^27/2^i) + 1/2^k) := by
  let t := high s a
  have hd := Grouped.partition s a hl
  have hp := charge v s a i (h := k) hs hv ht (by omega)
  refine le_trans ?_ (add_le_add (le_refl (Grouped.cost v (Grouped.low s a))) (add_le_add (abnormal v s a i hv) hp))
  unfold Grouped.cost
  simp only [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun R _ => Finset.expect_le_expect fun z _ => ?_
  refine le_trans ?_ (add_le_add le_rfl (flag_union (p :=
    (v.ok R z a ∧ ¬regular v t a i R z) ∨
    (regular v t a i R z ∧ uses a v t (Grouped.low s a) R z)) id))
  refine flag_union fun h => (Grouped.split s a v hl R z h).imp_right ?_
  intro hu
  by_cases hr : regular v t a i R z
  · exact Or.inr ⟨hr,hu⟩
  obtain ⟨_,_,_,hg,_⟩ := hu
  exact Or.inl ⟨hg,hr⟩
end Circuit.Narrow
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
