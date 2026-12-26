module
public import FormalProof4FHE.TFHE.PBSSparseLinked
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Pair
open Double Triple.Dormant Transcript
open scoped Classical
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

def mass (f : α → β) (z : β) := 𝔼 a, flag (f a = z)
def energy (f : α → β) := ∑ z, mass f z ^ 2

omit [Fintype β] in
theorem mass_nonneg (f : α → β) (z : β) : 0 ≤ mass f z :=
  Finset.expect_nonneg fun _ _ => flag_nonneg _

theorem energy_nonneg (f : α → β) : 0 ≤ energy f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem push (f : α → β) (g : β → ℝ) :
    (𝔼 a, g (f a)) = ∑ z, mass f z * g z := by
  simp only [mass,Finset.expect_mul,← Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a)]
  · rw [flag_true rfl,one_mul]
  · exact fun b _ hn => by rw [flag_false (Ne.symm hn),zero_mul]
  exact fun h => (h (Finset.mem_univ _)).elim

theorem diagonal (f : α → β) : (𝔼 a, mass f (f a)) = energy f := by
  rw [push]
  simp only [energy,sq]

theorem collision (f : α → β) :
    (𝔼 u, 𝔼 v, flag (f u = f v)) = energy f := by
  rw [Finset.expect_comm]
  exact diagonal f
end Circuit.Pair
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
