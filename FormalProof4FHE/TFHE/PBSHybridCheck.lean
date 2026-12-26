module
public import FormalProof4FHE.TFHE.PBSHybridAccount
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Hybrid
open Triple.Dormant
set_option exponentiation.threshold 8192
open Margin (Quote)

theorem checked {d w p q : ℕ} (Q : Quote d) (h : check Q w p q) : Budget d p q := by
  obtain ⟨hw,hr⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hd,hu,hm,hpq,hp,hq,hs⟩ := of_decide_eq_true hr
  have he := (Rat.cast_le (K := ℝ)).mpr hm
  push_cast at he
  have room : Room d (2*d-1) := ⟨hd,hu,he⟩
  obtain ⟨L⟩ := Q.certified
  refine ⟨hd,hpq,?_⟩
  intro t n bits rows os o
  by_cases ho : computed os o
  · refine (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (both t d bits rows os o hd ho L) (multiplier_pos os o))).trans ?_
    by_cases hx : o.1 = o.2
    · simp only [hx,ne_eq,not_true_eq_false,and_false,ite_false,multiplier,ite_true]
      have hh := (Rat.cast_le (K := ℝ)).mpr hq
      unfold pair at hh
      push_cast at hh
      rw [initial_eq,factor]
      exact hh
    simp only [multiplier,ho,hx,ne_eq,not_false_eq_true,and_self,ite_true,ite_false]
    exact pair_bound _ _ hp
  refine (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mixed_average t d bits rows os o L room ho hw)
      (multiplier_pos os o))).trans ?_
  simp only [multiplier,ho,false_and,ite_false,ite_self]
  have hh := (Rat.cast_le (K := ℝ)).mpr hs
  unfold single at hh
  push_cast at hh
  rw [initial_eq,factor]
  exact hh
end Circuit.Hybrid
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
