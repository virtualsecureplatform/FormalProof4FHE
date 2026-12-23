module
public import FormalProof4FHE.TFHE.PBSPhaseSumMany
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.PhaseSum
open Double Triple.Dormant
open scoped Classical
variable {X S Y B A : Type} [Fintype X] [Fintype S] [Fintype B] [Fintype A] [AddCommGroup A]

variable (sample : S → X → Y) (state : Y → S) (label : Y → B)
variable (w : Y → A) (L : List (Y → A)) (F : S → A → ℝ)
variable (v : B → A) (r : ℕ) (z : A)

variable {K e : ℝ}

def fibres (v : B → A) (r : ℕ) (D : ℕ) :=
  ∀ z, (Finset.univ.filter fun t => displacement v r t = z).card ≤ D

theorem lift (D : ℕ) (hd : fibres v r D) (H : A → ℝ) :
    power v r H z ≤ (D:ℝ) * ∑ a, H a ^ 2 := by
  rw [power,← Finset.sum_fiberwise Finset.univ (displacement v r)]
  have he : (∑ a, H a^2) = ∑ a, H (z+a)^2 :=
    (Fintype.sum_equiv (Equiv.addLeft z) _ _ (fun _ => rfl)).symm
  rw [he,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  refine (Finset.sum_congr rfl (g := fun _ => H (z+a)^2) ?_).trans_le ?_
  · intro t ht
    rw [(Finset.mem_filter.mp ht).2]
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd a)) (sq_nonneg _)
end Circuit.PhaseSum
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
