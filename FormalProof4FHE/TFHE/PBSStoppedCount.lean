module
public import FormalProof4FHE.TFHE.PBSStoppedRestrict
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Stopped
open Triple.Dormant Hybrid
variable {X : Type} [Fintype X]

open Classical in
def count (p : X → Prop) := (Finset.univ.filter p).card

theorem counted (p : X → Prop) : (𝔼 x, flag (p x)) = count p / (Fintype.card X : ℝ) := by
  classical
  rw [Fintype.expect_eq_sum_div_card]
  unfold flag count
  rw [← Finset.sum_filter]
  simp

theorem both (p q : Prop) : flag (p ∧ q) = flag p * flag q := by
  by_cases h : p <;> simp [h]

def excess (a b : X → Prop) : ℤ :=
  (Fintype.card X:ℤ) * count (fun x => a x ∧ b x) - (count a : ℤ) * count b

theorem cross [Nonempty X] (a b : X → Prop) :
    (𝔼 x, flag (b x) * (flag (a x) - (𝔼 v, flag (a v)))) =
      (excess a b:ℝ) / (Fintype.card X:ℝ)^2 := by
  simp only [mul_sub,Finset.expect_sub_distrib,←Finset.expect_mul,←both,counted,excess]
  have he : count (fun x => b x ∧ a x) = count (fun x => a x ∧ b x) :=
    congrArg count (funext fun x => propext and_comm)
  rw [he]
  push_cast
  have hp : (0:ℝ) < Fintype.card X := by positivity
  field_simp
end Circuit.Stopped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
