module
public import FormalProof4FHE.TFHE.PBSGroupedDeduct
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Grouped
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
set_option exponentiation.threshold 4096

theorem estimate (m : ℕ) :
    ∀ {ρ : Type} [Fintype ρ] [Nonempty ρ] (v : Exposure.Trace ρ) (s : Finset Op) (i : ℕ),
    s.card + (8-i) = m → orderedEdges s → ready v s → admit s i → cost v s ≤ amount s.card i := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro ρ _ _ v s i hm hs hv ht
    by_cases he : s.Nonempty
    · obtain ⟨p,hp,hl⟩ := Finset.exists_max_image s Prod.fst he
      have hl' : lastAt s p.1 := hl
      have hn : (high s p.1).Nonempty := ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
      have hu := Finset.card_pos.mpr hn
      by_cases hd : (high s p.1).card + 22*i ≤ 198
      · refine deduct v s p.1 i hs hl' hv ht hu hd ?_
        have hq := partition s p.1 hl'
        exact ih ((low s p.1).card + (8-i)) (by omega) v _ i rfl
          (fun e h => hs e (Finset.mem_filter.mp h).1)
          (fun e h => hv e (Finset.mem_filter.mp h).1) (stay s p.1 i ht)
      have hj := proceed s p.1 i ht (not_le.mp hd)
      have hi := hj.1
      have hc := Finset.card_image_of_injective s (injective p.1)
      refine le_trans ?_ (moved (g := s.card) ht.1).le
      refine promote v s p.1 hs hl' hn hv ?_
      intro σ _ _ w hw
      rw [← hc]
      exact ih (_ + (8-(i+1))) (by rw [hc];omega) w _ _ rfl (ordered p.1 s hs) hw hj
    rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.card_empty]
    exact empty v i

theorem bound {ρ : Type} [Fintype ρ] [Nonempty ρ] (v : Exposure.Trace ρ) (s : Finset Op)
    (hs : orderedEdges s) (hv : ready v s) (hg : s.card ≤ 960) :
    cost v s ≤ 1/2^57 := by
  have hh : admit s 0 := ⟨by decide,hg,
    (Finset.card_le_card (Finset.filter_subset _ _)).trans hg⟩
  refine (estimate _ v s 0 rfl hs hv hh).trans ?_
  have ht : (units s.card:ℝ) ≤ 2040 := by
    exact_mod_cast (show units s.card ≤ 2040 by unfold units;omega)
  unfold amount
  exact (mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ 2^(569-11*0)/2^637)).trans
    (by norm_num)
end Circuit.Grouped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
