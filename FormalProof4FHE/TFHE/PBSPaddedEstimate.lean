module
public import FormalProof4FHE.TFHE.PBSPaddedRoom
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Padded
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Grouped (high low live turn)
set_option exponentiation.threshold 4096
variable {g e a m : ℕ}

theorem estimate (h : fits g e a m) (l : ℕ) :
    ∀ {ρ : Type} [Fintype ρ] [Nonempty ρ] (v : Exposure.Trace ρ) (s : Finset Op) (i : ℕ),
    s.card + (m-i) = l → orderedEdges s → Grouped.ready v s → i ≤ m →
      room g e a i s → Grouped.cost v s ≤ allowance e i s.card := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro ρ _ _ v s i hl hs hv hi hr
    by_cases he : s.Nonempty
    · obtain ⟨p,hp,hw⟩ := Finset.exists_max_image s Prod.fst he
      have hx : lastAt s p.1 := hw
      have hn : (high s p.1).Nonempty := ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
      have hu := Finset.card_pos.mpr hn
      have hc := Grouped.partition s p.1 hx
      by_cases hd : s.card + (high s p.1).card + 33*i + 2*e + 11*a ≤ 1778
      · have hl' := ih ((low s p.1).card + (m-i)) (by omega) v _ i rfl
          (fun b h => hs b (Finset.mem_filter.mp h).1)
          (fun b h => hv b (Finset.mem_filter.mp h).1) hi (stay s p.1 i hr)
        refine (Slope.peel v s p.1 (a+i) (k := 889-(e+11*i)) hs hx hv (by omega)).trans ?_
        refine (add_le_add hl' (payment _ _ hu h hi)).trans_eq ?_
        rw [allowance,allowance,allowance,←add_mul,←Nat.cast_add,Nat.add_comm,hc]
      have hj := proceed s p.1 i hr (not_le.mp hd)
      have ht := show i < m from lt_of_le_of_ne hi fun he => stop s h (he ▸ hr)
      have hh := Finset.card_image_of_injective s (Grouped.injective p.1)
      refine le_trans ?_ (move_price (e := e) i s.card).le
      refine Grouped.promote v s p.1 hs hx hn hv ?_
      intro σ _ _ w hw
      rw [←hh]
      exact ih (_ + (m-(i+1))) (by rw [hh];omega) w _ _ rfl (Grouped.ordered p.1 s hs) hw ht hj
    rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.card_empty]
    refine (Slope.empty v i).trans ?_
    rw [Slope.reserve,allowance,Nat.cast_zero,zero_mul,zero_mul]

theorem price (s : Finset Op) (h : fits g e a m) (hs : orderedEdges s) (hg : s.card ≤ g) :
    budget s (s.card * (1/2^e)) := by
  intro ρ _ _ v hv
  simpa only [allowance,mul_zero,add_zero] using
    estimate h _ v s 0 rfl hs hv (Nat.zero_le _) (initial s hg)
end Circuit.Padded
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
