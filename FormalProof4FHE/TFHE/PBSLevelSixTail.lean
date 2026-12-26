module
public import FormalProof4FHE.TFHE.PBSLevelSixLimits
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.LevelSix
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open MixedCount (C point useful count pool odd)
open TwoWeights (tuned)
open Letters (places)
variable {n : ℕ}
set_option exponentiation.threshold 26000
variable (q : Tuple n) (a : C) (v : Fin n → C)
variable (cs : Fin n → Cipher)


def rest (u : Fin n → Rotor.C) := ∑ j, outside (u j)

theorem sparse (h : ¬ useful q) (ha : odd a) (hc : 45 ≤ (places q (point a)).card)
    (hv : ∀ j, q j = point (a * v j)) : rest (lower ∘ v) ≤ 250 := by
  have he (b : C) : ∑ j ∈ Finset.univ.filter (fun i => v i = b), outside (lower (v j)) ≤
      base b * outside (lower b) + 2 * MixedCount.copies q a b := by
    rw [Finset.sum_congr rfl (g := fun _ => outside (lower b))
      (fun i hi => congrArg (fun x => outside (lower x)) ((Finset.mem_filter.mp hi).2)),
      Finset.sum_const,smul_eq_mul]
    have hs : Finset.univ.filter (fun i => v i = b) ⊆ places q (point (a*b)) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hv i).trans (by rw [(Finset.mem_filter.mp hi).2])⟩
    by_cases ho : outside (lower b) = 0
    · simp only [ho,mul_zero,zero_add,Nat.zero_le]
    have hx : outside (lower b) = 1 := by
      unfold outside at ho ⊢
      split_ifs at * <;> omega
    rw [hx,mul_one,mul_one]
    exact (Finset.card_le_card hs).trans (room q a b ha hc h ho)
  have hu : ¬16 ≤ (pool q a).length := fun hh => h ⟨a,ha,hc,.inl hh⟩
  rw [rest,← Finset.sum_fiberwise Finset.univ v]
  refine (Finset.sum_le_sum fun b _ => he b).trans ?_
  rw [Finset.sum_add_distrib,first_table,←Finset.mul_sum,←MixedCount.length]
  omega
end Circuit.LevelSix
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
