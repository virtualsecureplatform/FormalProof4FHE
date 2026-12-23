module
public import FormalProof4FHE.TFHE.PBSFringePeel
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Fringe
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Rectangle Exposure
open Grouped (high low)
variable {g e b : ℕ}

theorem rate (d : ℕ) (hd : 1 ≤ d) :
    d*(2^21/2^(22+e)) + 1/2^(e+1) ≤ d*((1:ℝ)/2^e) := by
  have hn : (1:ℝ) ≤ d := by exact_mod_cast hd
  have ha : (2:ℝ)^21/2^(22+e) = 1/2^(e+1) := by
    rw [div_eq_div_iff (by positivity) (by positivity),one_mul,←pow_add,
      show 21+(e+1) = 22+e by omega]
  rw [ha,pow_succ]
  field_simp
  linarith only [hn]

theorem group {ρ : Type} [Fintype ρ] [Nonempty ρ] (v : Exposure.Trace ρ)
    (s : Finset Op) (a : ℕ) (hs : orderedEdges s) (hl : lastAt s a) (hv : prepared v s)
    (hn : 1 ≤ (high s a).card) (he : 35 ≤ e) (hh : s.card + (high s a).card + 3*e ≤ 2653) :
    Grouped.cost v s ≤ Grouped.cost v (low s a) + (high s a).card * (1/2^e) :=
  (peel v s a (22+e) (k := e+1) hs hl hv (by omega) (by omega)).trans
    (add_le_add le_rfl (rate _ hn))

open FanIn (here smaller)
theorem ordered_price (s : Finset Op) (hs : orderedEdges s) (h : FanIn.regular s b)
    (he : 35 ≤ e) (hh : b + 3*e ≤ 2653) : budget s (s.card * (1/2^e)) := by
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
      refine (group v s p.1 hs hx hv (Finset.card_pos.mpr hn) he
        ((Nat.add_le_add_right (here s h p.1 hx hn) _).trans hh)).trans ?_
      refine (add_le_add hr le_rfl).trans_eq ?_
      rw [←add_mul,←Nat.cast_add,Nat.add_comm,
        Grouped.partition s p.1 hx]
    rw [Finset.not_nonempty_iff_eq_empty.mp hc,Finset.card_empty,Nat.cast_zero,zero_mul]
    simpa only [Slope.reserve,Nat.cast_zero,zero_mul] using Slope.empty v 0
end Circuit.Fringe
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
