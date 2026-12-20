module
public import FormalProof4FHE.TFHE.PBSBandsFront
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Bands
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Narrow (sourceAt prepared)
set_option exponentiation.threshold 4096
variable {ρ : Type} [Fintype ρ] [Nonempty ρ] (v : Exposure.Trace ρ) (s : Finset Op) (a : ℕ)

theorem promote {b : ℝ} (hs : orderedEdges s) (hl : lastAt s a)
    (ha : (Grouped.high s a).Nonempty) (hv : prepared v s)
    (ht : ∀ {σ : Type} [Fintype σ] [Nonempty σ] (w : Exposure.Trace σ),
      prepared w (s.image (Grouped.turn a)) → Grouped.cost w (s.image (Grouped.turn a)) ≤ b) :
    Grouped.cost v s ≤ 2048*b := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨hp₁,hp₂⟩ := Finset.mem_filter.mp hp
  obtain ⟨α,_,_,F,hf,hq⟩ := (show sourceAt v a from hp₂ ▸ (hv p hp₁).1)
  let P R z := Grouped.possible a s (v.get R z)
  have hh (R) : (𝔼 z, flag (Grouped.event v s R z)) ≤
      ∑ i, 𝔼 z, 𝔼 u, flag (v.ok R z a ∧ P R z (F i R u)) := by
    refine le_trans ?_ (hf.2 R (P R) ?_)
    · refine Finset.expect_le_expect fun z _ => monoFlag ?_
      rintro ⟨hg,u,hu,hn,he⟩
      exact ⟨hp₂ ▸ hg p hp₁,u,hu,hn,by rwa [applied,replace_eq]⟩
    intro z z' x h
    rintro ⟨u,hu,hn,he⟩
    exact ⟨u,hu,hn,(Exposure.stable u a (fun e h => hs e (hu h))
      (fun e h => hl e (hu h)) _ _ h x).symm.trans he⟩
  have hi (i) : (𝔼 R, 𝔼 z, 𝔼 u, flag (v.ok R z a ∧ P R z (F i R u))) ≤ b := by
    refine le_trans ?_ (ht (Grouped.front v (F i)) (rotated v _ a s (hf.1 i) (hq i) hv))
    unfold Grouped.cost
    apply Finset.expect_le_expect
    intro R _
    rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm]
    refine Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun z _ => monoFlag ?_
    exact fun h => Grouped.witness v (F i) a s hs hl R z u h.1 h.2
  refine (Finset.expect_le_expect fun R _ => hh R).trans ?_
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
end Circuit.Bands
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
