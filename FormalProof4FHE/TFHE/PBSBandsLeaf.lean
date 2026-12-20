module
public import FormalProof4FHE.TFHE.PBSBandsEstimate
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Bands
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Grouped (high event uses targets turn)
variable {ρ : Type} [Fintype ρ] [Nonempty ρ] (v : Exposure.Trace ρ)
  (s : Finset Op) (a : ℕ)

theorem prob (b : ℕ) (hb : b ≤ a) (hs : orderedEdges s) (hl : ∀ p ∈ s, p.1 < a)
    (ha : Narrow.sourceAt v a) :
    (𝔼 R, 𝔼 z, flag (v.ok R z a ∧ Leaf.wanted v s a b R z (v.get R z a))) ≤ (AngleCount.discount:ℝ) * Folded.price s.card := by
  obtain ⟨α,_,_,F,hf,hh⟩ := ha
  have hu (R) :
      (𝔼 z, flag (v.ok R z a ∧ Leaf.wanted v s a b R z (v.get R z a))) ≤
      ∑ i, 𝔼 z, 𝔼 u, flag (v.ok R z a ∧ Leaf.wanted v s a b R z (F i R u)) := by
    refine hf.2 R (Leaf.wanted v s a b R) ?_
    intro z z' x he hp
    rw [Leaf.wanted,Leaf.stable _ _ a b hb x he,Grouped.same s a hs hl _ _ he] at hp
    exact hp
  have hv (i : Exposure.Cell) :
      (𝔼 R, 𝔼 z, 𝔼 u, flag (v.ok R z a ∧ Leaf.wanted v s a b R z (F i R u))) ≤
        (AngleCount.discount:ℝ) * Folded.price s.card / 2048 := by
    rw [Finset.expect_comm]
    apply Finset.expect_le Finset.univ_nonempty
    intro z _
    refine le_trans ?_ ((hh i).lists s.card (decide (b = a)) (fun R => Leaf.encode (v.get R z b))
      (fun R => Parity.menu _ (Leaf.pool s (v.get R z))))
    exact Finset.expect_le_expect fun R _ =>
      Finset.expect_le_expect fun u _ => monoFlag fun h => Leaf.listed s a b hs hl hb _ _ h.2
  refine (Finset.expect_le_expect fun R _ => hu R).trans ?_
  rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum fun i _ => hv i).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem peel (hs : orderedEdges s) (hl : lastAt s a)
    (hv : Narrow.prepared v s) (hc : (high s a).card = 1) :
    Grouped.cost v s ≤ Grouped.cost v (Grouped.low s a) + (AngleCount.discount:ℝ) * Folded.price (Grouped.low s a).card := by
  obtain ⟨⟨k,b⟩,hk⟩ := Finset.card_eq_one.mp hc
  have hm : (k,b) ∈ high s a := hk.symm ▸ Finset.mem_singleton_self _
  obtain ⟨hp,ha⟩ := Finset.mem_filter.mp hm
  change k = a at ha
  subst k
  refine le_trans ?_ (add_le_add (le_refl (Grouped.cost v (Grouped.low s a))) (prob v (Grouped.low s a) a b (hs _ hp)
    (fun p h => hs p (Finset.mem_filter.mp h).1) (fun _ h => (Finset.mem_filter.mp h).2)
    (hv _ hp).1))
  unfold Grouped.cost
  simp only [←Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun R _ => Finset.expect_le_expect fun z _ => flag_union ?_
  exact fun h => (Grouped.split s a v hl R z h).imp_right (Leaf.singleton v s a b hk R z)
end Circuit.Bands
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
