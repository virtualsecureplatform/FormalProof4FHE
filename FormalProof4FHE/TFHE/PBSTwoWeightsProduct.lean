module
public import FormalProof4FHE.TFHE.PBSTwoWeightsGain
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.TwoWeights
open Double Triple.Dormant Transcript Harmonic
variable {n : ℕ}
open scoped Classical
variable (w : Weight)
variable (k : Tuple n)
def scale := ∏ j, gain w (k j)
def price (A : Finset (Tuple n)) := ∑ k ∈ A, (scale w k)⁻¹

theorem gain_pos (a : Z) : 0 < gain w a := lt_of_lt_of_le zero_lt_one (lower w a)
theorem scale_pos : 0 < scale w k := Finset.prod_pos fun _ _ => gain_pos _ _

theorem mono {A B : Finset (Tuple n)} (h : A ⊆ B) : price w A ≤ price w B :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => inv_nonneg.mpr (scale_pos _ _).le)

theorem plus (A B : Finset (Tuple n)) : price w (A ∪ B) ≤ price w A + price w B := by
  unfold price
  rw [←Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => inv_nonneg.mpr (scale_pos w i).le)
end Circuit.TwoWeights
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
