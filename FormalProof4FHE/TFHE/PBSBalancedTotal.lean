module
public import FormalProof4FHE.TFHE.PBSBalancedLedger
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Balanced
open Double Triple.Dormant Fiber Exposure Expansion Expansion.Term
open Grouped (high low)
variable {k K b e m : ℕ} (s : Finset Op)
theorem total (hk : 1 ≤ k) (hw : k ≤ K)
    (hc : DoubleView.fits k e m) (hb : b+4*e ≤ 2472)
    (ho : orderedEdges s) (ht : covered s k K b) (hn : s.card ≤ 5517) :
    Leaf.budget s (book K e s.card) := by
  intro ρ _ _ v hv
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hf : s.card ≤ k
    · exact (DoubleView.supply hc s ho hf v (Leaf.ready v s hv)).trans (first hf hw)
    obtain ⟨p,hp,hl⟩ := Finset.exists_max_image s Prod.fst (Finset.card_pos.mp (by omega))
    have hx : lastAt s p.1 := hl
    have he := Finset.card_pos.mpr (show (high s p.1).Nonempty from ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩)
    have hh := Grouped.partition s p.1 hx
    have hq : low s p.1 ⊆ s := Finset.filter_subset _ _
    have hs : low s p.1 ⊂ s :=
      Finset.ssubset_iff_of_subset hq |>.mpr ⟨p,hp,by simp [Grouped.low]⟩
    have hg := ih _ hs (fun q h => ho q (hq h)) (inherited ht hq) (by omega) (fun q h => hv q (hq h))
    by_cases hd : (high s p.1).card = 1
    · have hl' : (low s p.1).card + 1 = s.card := by omega
      refine (Leaf.peel v s p.1 ho hx hv hd).trans ((add_le_add hg le_rfl).trans ?_)
      rw [←hl']
      exact one (by omega) (by omega)
    obtain ⟨hu,hb'⟩ := ht s (Finset.Subset.refl _) _ hx (by omega)
    have h := DoubleView.rule (m := 0) hb v s p.1 0 ho hx (Leaf.ready v s hv) he le_rfl (by omega)
    refine h.trans ((add_le_add hg le_rfl).trans ?_)
    rw [←hh]
    exact many (hh.trans_le hu)
end Circuit.Balanced
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
