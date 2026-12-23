module
public import FormalProof4FHE.TFHE.PBSShuffleSumDouble
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.ShuffleSum
open Double Triple.Dormant Transcript
open scoped Classical
variable {B A : Type} [Fintype B] [AddCommGroup A]
variable {X S Y : Type} [Fintype X] [Fintype S] (sample : S → X → Y) (state : Y → S)
open PhaseSum (walk weight regular)

theorem test (u : B → ℝ) (C : ℝ)
    (hu : ∀ p : B → ℝ, unitMass p → ∑ b, p b * u b ≤ C) :
    ∑ b, (u b)^2 ≤ C^2 := by
  let d := ∑ b, (u b)^2
  have hd : 0 ≤ d := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hd.eq_or_lt with hz|hz
  · exact hz.ge.trans (sq_nonneg _)
  have hm : unitMass (fun b => u b / √d) := by
    simp only [unitMass,div_pow,← Finset.sum_div,Real.sq_sqrt hd]
    exact (div_self hz.ne').le
  have hh := hu _ hm
  simp only [div_mul_eq_mul_div,←sq,← Finset.sum_div] at hh
  change d / √d ≤ C at hh
  rw [Real.div_sqrt] at hh
  exact (Real.sq_sqrt hd).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2)

omit [Fintype S] in
theorem move (v : B → A) (L : List (Y → A)) (p : B → ℝ) (f : A → ℝ) (s : S) (z : A) :
    walk sample state L (fun _ => mix v p f) s z =
      ∑ b, p b * walk sample state L (fun _ => f) s (z+v b) := by
  induction L generalizing s z with
  | nil => rfl
  | cons a L ih =>
    simp only [walk,PhaseSum.step,ih]
    rw [Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp_rw [add_right_comm z _ (v b)]
    rw [Finset.mul_expect]
end Circuit.ShuffleSum
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
