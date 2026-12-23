module
public import FormalProof4FHE.TFHE.PBSFringeSplit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Fringe
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Grouped (high low)
open FanIn (here smaller)
variable {b e : ℕ}

/-- The charge for a group increases the index by the size of the group.
Different groups pay from disjoint intervals of the same finite sum. -/
theorem total (s : Finset Op) (hs : orderedEdges s) (h : FanIn.regular s b)
    (he : 35 ≤ e) (hh : b + 3*e ≤ 2653) :
    budget s (((balance b : ℝ) - balance (b-s.card))/(512*2^e)) := by
  intro ρ _ _ v hv
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hc : s.Nonempty
    · obtain ⟨p,hp,hl⟩ := Finset.exists_max_image s Prod.fst hc
      have hx : lastAt s p.1 := hl
      have hn : (high s p.1).Nonempty := ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
      have hq : low s p.1 ⊆ s := Finset.filter_subset _ _
      have hu : low s p.1 ⊂ s :=
        Finset.ssubset_iff_of_subset hq |>.mpr ⟨p,hp,by simp [Grouped.low]⟩
      have hr := ih _ hu (fun q h => hs q (hq h)) (smaller s _ h hq) (fun q h => hv q (hq h))
      have ho := here s h p.1 hx hn
      have hd := Grouped.partition s p.1 hx
      obtain ⟨i,k,hi,hk,hp⟩ := split_fee (x := b-s.card) he (Finset.card_pos.mpr hn)
        (by omega)
      refine (peel v s p.1 i (k := k) hs hx hv hi (by omega)).trans
        ((add_le_add hr hp).trans ?_)
      have ha := accumulate (b-s.card) (high s p.1).card
      rw [show b-s.card+(high s p.1).card = b-(low s p.1).card by omega] at ha ⊢
      rw [←add_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have ha' : (balance (b-s.card) : ℝ) +
          (high s p.1).card * (tariff (b-(low s p.1).card) : ℝ) ≤
          balance (b-(low s p.1).card) := by exact_mod_cast ha
      linarith only [ha']
    rw [Finset.not_nonempty_iff_eq_empty.mp hc]
    simpa only [Finset.card_empty,tsub_zero,sub_self,zero_div,Slope.reserve,Nat.cast_zero,zero_mul]
      using Slope.empty v 0

theorem capped (s : Finset Op) (hs : orderedEdges s) (h : FanIn.regular s b)
    (he : 35 ≤ e) (hh : b + 3*e ≤ 2653) (hb : s.card < b) :
    budget s (68 * (1/2^e)) := by
  intro ρ _ _ v hv
  refine (total s hs h he hh v hv).trans ?_
  have hu := (monotone (show b ≤ 2548 by omega)).trans ceiling
  have hl := monotone (show 1 ≤ b-s.card by omega)
  have hc : (balance b:ℝ) ≤ balance (b-s.card) + (68:ℝ)*512 := by
    exact_mod_cast (show balance b ≤ balance (b-s.card) + 68*512 by omega)
  rw [div_le_iff₀ (by positivity)]
  convert sub_le_iff_le_add.mpr (hc.trans_eq (add_comm _ _)) using 1
  field_simp
end Circuit.Fringe
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
