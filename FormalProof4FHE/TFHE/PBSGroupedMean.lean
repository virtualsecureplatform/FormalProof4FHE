module
public import FormalProof4FHE.TFHE.PBSGroupedEstimate
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Grouped
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Chronology
variable {n : ℕ} (bits : Fin (n+1) → Bool) (k : Secret) (t : Twiddles)
  (e : Fin (n+1) → Word) (r : RowWords)
variable (os : List Op) (o : Op)

theorem mean (hn : (graph n (o::os)).Nodup) (hg : (o::os).length ≤ 960) :
    (𝔼 R, 𝔼 z, flag (Chronology.event bits k t e r os o R z)) ≤ 1/2^57 := by
  let es := insert (edge n os.length o) (graph n os).toFinset
  have hs (p : Op) (h : p ∈ es) : p.2 ≤ p.1 ∧ p.1 < n+1+os.length := by
    have hp : p ∈ graph n (o::os) := by
      rw [←List.mem_toFinset,graph,List.toFinset_cons]
      exact h
    obtain ⟨he,hl⟩ := graph_ok n (o::os) p hp
    rw [List.length_cons] at hl
    exact ⟨he,Nat.lt_of_succ_lt_succ hl⟩
  have hv (p : Op) (h : p ∈ es) : Available (Chronology.trace bits k t e r os) p.1 ∧
      Available (Chronology.trace bits k t e r os) p.2 :=
    ⟨Chronology.available _ _ _ _ _ _ _ (hs p h).2,Chronology.available _ _ _ _ _ _ _ ((hs p h).1.trans_lt (hs p h).2)⟩
  have hc : es.card ≤ 960 := by
    rw [show es = (graph n (o::os)).toFinset by rw [graph,List.toFinset_cons],
      List.toFinset_card_of_nodup hn,graph_length]
    exact hg
  refine le_trans ?_ (bound (Chronology.trace bits k t e r os) es (fun p h => (hs p h).1) hv hc)
  refine Finset.expect_le_expect fun R _ => Finset.expect_le_expect fun z _ => monoFlag ?_
  intro h
  obtain ⟨T,hT,he⟩ := Chronology.relation bits k t e r os o hn R z h
  refine ⟨?_,_,Finset.insert_subset_insert _ hT,Finset.insert_nonempty _ _,he⟩
  intro p _
  exact Chronology.full _ _ _ _ _ os (not_not.mp h.1) _
end Circuit.Grouped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
