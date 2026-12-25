module
public import FormalProof4FHE.TFHE.PBSSlopeDeduct
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Slope
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
set_option exponentiation.threshold 4096

theorem estimate (m : ℕ) :
    ∀ {ρ : Type} [Fintype ρ] [Nonempty ρ] (v : Exposure.Trace ρ) (s : Finset Op) (i : ℕ),
    s.card + (8-i) = m → orderedEdges s → Grouped.ready v s → admit s i → Grouped.cost v s ≤ reserve s.card i := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro ρ _ _ v s i hm hs hv ht
    by_cases he : s.Nonempty
    · obtain ⟨p,hp,hl⟩ := Finset.exists_max_image s Prod.fst he
      have hl' : lastAt s p.1 := hl
      have hn : (Grouped.high s p.1).Nonempty := ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
      have hu := Finset.card_pos.mpr hn
      by_cases hd : (Grouped.high s p.1).card + 33*i ≤ 286
      · refine deduct v s p.1 i hs hl' hv ht hu hd ?_
        have hq := Grouped.partition s p.1 hl'
        exact ih ((Grouped.low s p.1).card + (8-i)) (by omega) v _ i rfl
          (fun e h => hs e (Finset.mem_filter.mp h).1)
          (fun e h => hv e (Finset.mem_filter.mp h).1) (stay s p.1 i ht)
      have hj := proceed s p.1 i ht (not_le.mp hd)
      have hi := hj.1
      have hc := Finset.card_image_of_injective s (Grouped.injective p.1)
      refine le_trans ?_ (rotate_budget (g := s.card) (i := i)).le
      refine Grouped.promote v s p.1 hs hl' hn hv ?_
      intro σ _ _ w hw
      rw [← hc]
      exact ih (_ + (8-(i+1))) (by rw [hc];omega) w _ _ rfl (Grouped.ordered p.1 s hs) hw hj
    rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.card_empty]
    exact empty v i

theorem bound {ρ : Type} [Fintype ρ] [Nonempty ρ] (v : Exposure.Trace ρ) (s : Finset Op)
    (hs : orderedEdges s) (hv : Grouped.ready v s) (hg : s.card ≤ 1356) :
    Grouped.cost v s ≤ 1/2^57 := by
  have hh : admit s 0 := ⟨by decide,hg,
    (Finset.card_le_card (Finset.filter_subset _ _)).trans hg⟩
  refine (estimate _ v s 0 rfl hs hv hh).trans ?_
  unfold reserve
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hg) (by positivity)).trans
    (by norm_num)
end Circuit.Slope
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
