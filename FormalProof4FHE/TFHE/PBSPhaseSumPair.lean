module
public import FormalProof4FHE.TFHE.PBSQuarterCheck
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

theorem push_square (f : X → S) (g : S → ℝ) :
    (𝔼 x, g (f x))^2 ≤ Pair.energy f * ∑ s, (g s)^2 := by
  rw [Pair.push]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem refine_energy (f : X → B) (g : X → S) :
    Pair.energy (fun x => (f x,g x)) ≤ Pair.energy f := by
  rw [←Pair.collision,←Pair.collision]
  exact Finset.expect_le_expect fun _ _ =>
    Finset.expect_le_expect fun _ _ => monoFlag fun h => congrArg Prod.fst h

theorem pair_square (f : X → B) (g : X → S) (F : S → B → ℝ)
    {e : ℝ} (he : Pair.energy f ≤ e) :
    (𝔼 x, F (g x) (f x))^2 ≤ e * ∑ s, ∑ b, (F s b)^2 := by
  refine (push_square (fun x => (f x,g x)) (fun y => F y.2 y.1)).trans ?_
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  exact mul_le_mul_of_nonneg_right ((refine_energy f g).trans he)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
end Circuit.PhaseSum
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
