module
public import FormalProof4FHE.TFHE.PBSDoubleViewSchur
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.DoubleView
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable {α β V : Type} [Fintype α] [Fintype β] [Fintype V]
    (A : Cell → α → Prop) (B : Cell → β → Prop)
    (f : Cell → α → V) (g : Cell → β → V)

def bucketMass (m : V) := ∑ i, 𝔼 x, flag (A i x ∧ f i x = m)

def overlap :=
  ∑ i, 𝔼 x, ∑ j, 𝔼 y, flag (A i x ∧ B j y ∧ f i x = g j y)

theorem identity (a b : Prop) (x y : V) :
    (∑ m, flag (a ∧ x = m) * flag (b ∧ y = m)) = flag (a ∧ b ∧ x = y) := by
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · by_cases ha : a
    · simp [ha,eq_comm]
    simp [ha]
  intro m _ hm
  rw [flag_false (show ¬(a ∧ x=m) from fun h => hm h.2.symm),zero_mul]

theorem dot :
    (∑ m, bucketMass A f m * bucketMass B g m) = overlap A B f g := by
  unfold overlap bucketMass
  simp only [Finset.sum_mul,Finset.expect_mul]
  simp only [Finset.mul_sum,Finset.mul_expect]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [←Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [←Finset.expect_sum_comm]
  exact Finset.expect_congr rfl fun y _ => identity _ _ _ _

theorem compare {b : ℝ} (hf : overlap A A f f ≤ b) (hg : overlap B B g g ≤ b) :
    overlap A B f g ≤ b := by
  have h : 2 * overlap A B f g ≤ overlap A A f f + overlap B B g g := by
    rw [←dot,←dot,←dot,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun m _ => by linarith only [sq_nonneg (bucketMass A f m - bucketMass B g m)]
  linarith only [h,hf,hg]
end Circuit.DoubleView
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
