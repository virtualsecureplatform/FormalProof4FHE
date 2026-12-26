module
public import FormalProof4FHE.TFHE.PBSBandsPromote
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Bands
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Grouped (high low live turn)
open Padded (move_price)
open FanIn (room enough proceed stay stop initial)
variable {g e b m : ℕ}

theorem estimate (he : 26 ≤ e) (hc : b+4*e ≤ 2639) (h : enough g b 44 m) (l : ℕ) :
    ∀ {ρ : Type} [Fintype ρ] [Nonempty ρ] (v : Exposure.Trace ρ) (s : Finset Op) (i : ℕ),
    s.card + (m-i) = l → orderedEdges s → Narrow.prepared v s → i ≤ m →
      room g b 44 i s → Grouped.cost v s ≤ Padded.allowance e i s.card := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro ρ _ _ v s i hl hs hv hi hr
    by_cases he : s.Nonempty
    · obtain ⟨p,hp,hw⟩ := Finset.exists_max_image s Prod.fst he
      have hx : lastAt s p.1 := hw
      have hn : (high s p.1).Nonempty := ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
      have hu := Finset.card_pos.mpr hn
      have hc := Grouped.partition s p.1 hx
      by_cases hd : s.card + (high s p.1).card + 44*i ≤ b
      · have hl' := ih ((low s p.1).card + (m-i)) (by omega) v _ i rfl
          (fun b h => hs b (Finset.mem_filter.mp h).1)
          (fun b h => hv b (Finset.mem_filter.mp h).1) hi (stay s p.1 i hr)
        refine (Narrow.group (e := e+11*i) v s p.1 hs hx hv hu (by omega) (by omega)).trans ((add_le_add hl' le_rfl).trans_eq ?_)
        rw [Padded.allowance,Padded.allowance,←add_mul,←Nat.cast_add,Nat.add_comm,hc]
      have hj := proceed s p.1 i hr (not_le.mp hd)
      have ht := show i < m from lt_of_le_of_ne hi fun he => stop s h (he ▸ hr)
      have hh := Finset.card_image_of_injective s (Grouped.injective p.1)
      refine le_trans ?_ (move_price (e := e) i s.card).le
      refine promote v s p.1 hs hx hn hv ?_
      intro σ _ _ w hw
      rw [←hh]
      exact ih (_ + (m-(i+1))) (by rw [hh];omega) w _ _ rfl (Grouped.ordered p.1 s hs) hw ht hj
    rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.card_empty]
    refine (Slope.empty v i).trans ?_
    rw [Slope.reserve,Padded.allowance,Nat.cast_zero,zero_mul,zero_mul]

theorem price (s : Finset Op) (he : 26 ≤ e) (hc : b+4*e ≤ 2639) (h : enough g b 44 m) (hs : orderedEdges s) (hg : s.card ≤ g) :
    Narrow.budget s (s.card * (1/2^e)) := by
  intro ρ _ _ v hv
  simpa only [Padded.allowance,mul_zero,add_zero] using
    estimate he hc h _ v s 0 rfl hs hv (Nat.zero_le _) (initial s hg)


end Circuit.Bands
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
