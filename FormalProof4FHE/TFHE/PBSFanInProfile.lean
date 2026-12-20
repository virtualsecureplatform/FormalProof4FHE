module
public import FormalProof4FHE.TFHE.PBSFanInEstimate
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.FanIn
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Grouped (high low live turn)
open Padded (move_price)
variable {g e b r m : ℕ}

def regular (s : Finset Op) (b : ℕ) :=
  ∀ a : ℕ, (high s a).Nonempty →
    (s.filter fun p => p.1 ≤ a).card + (high s a).card ≤ b

theorem smaller (s w : Finset Op) (h : regular s b) (hw : w ⊆ s) :
    regular w b := by
  intro a ha
  have hh : high w a ⊆ high s a := Finset.filter_subset_filter _ hw
  exact (Nat.add_le_add (Finset.card_le_card (Finset.filter_subset_filter _ hw))
    (Finset.card_le_card hh)).trans (h a (ha.mono hh))

theorem here (s : Finset Op) (h : regular s b) (a : ℕ) (hl : lastAt s a)
    (hn : (high s a).Nonempty) : s.card + (high s a).card ≤ b := by
  have hx := h a hn
  rwa [Finset.filter_true_of_mem (fun p hp => hl p hp)] at hx

theorem ordered_price (s : Finset Op) (hs : orderedEdges s) (h : regular s b)
    (H : Rule b r e m) : Padded.budget s (s.card * (1/2^e)) := by
  intro ρ _ _ v hv
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases he : s.Nonempty
    · obtain ⟨p,hp,hl⟩ := Finset.exists_max_image s Prod.fst he
      have hx : lastAt s p.1 := hl
      have hn : (high s p.1).Nonempty := ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
      have hq : low s p.1 ⊆ s := Finset.filter_subset _ _
      have hu : low s p.1 ⊂ s :=
        Finset.ssubset_iff_of_subset hq |>.mpr ⟨p,hp,by simp [Grouped.low]⟩
      have hr := ih _ hu (fun q h => hs q (hq h)) (smaller s _ h hq) (fun q h => hv q (hq h))
      refine (H v s p.1 0 hs hx hv (Finset.card_pos.mpr hn) (Nat.zero_le _) (by
        simpa only [Nat.mul_zero,Nat.add_zero] using here s h p.1 hx hn)).trans ?_
      refine (add_le_add hr le_rfl).trans_eq ?_
      rw [Padded.allowance,mul_zero,add_zero,←add_mul,←Nat.cast_add,Nat.add_comm,
        Grouped.partition s p.1 hx]
    rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.card_empty,Nat.cast_zero,zero_mul]
    simpa only [Slope.reserve,Nat.cast_zero,zero_mul] using Slope.empty v 0

theorem under (s : Finset Op) (hs : orderedEdges s) (h : regular s b)
    (he : b + 3*e ≤ 2119) : Padded.budget s (s.card * (1/2^e)) :=
  fun v hv => ordered_price s hs h (from_tent (m := 0) he) v hv
end Circuit.FanIn
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
