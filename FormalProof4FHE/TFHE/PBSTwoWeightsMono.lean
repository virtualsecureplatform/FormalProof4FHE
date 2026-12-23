module
public import FormalProof4FHE.TFHE.PBSTwoWeightsArbitrary
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.TwoWeights
open Double Triple.Dormant Transcript Harmonic
variable (w : Weight)
open scoped Classical
variable {n : ℕ} (rows : RowLaws stock) (bits : Fin (n+1) → Bool) (t : Twiddles)
variable (os : List Op)
open Sparse (issued)
set_option exponentiation.threshold 18000
local notation "G" => os.length


theorem stronger {m : ℕ} (cs : Fin m → Cipher) :
    heavy w cs → RelationBands.heavy cs := by
  have hs : unpaid w cs ⊆ RelationBands.unpaid cs := Finset.inter_subset_right
  exact fun hh => lt_of_lt_of_le hh (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun b _ _ => inv_nonneg.mpr (Quarter.scale_pos b).le))

theorem improves : risk w rows bits t os ≤ RelationBands.risk rows bits t os :=
  Hybrid.mean_le rows fun _ => Finset.expect_le_expect fun _ _ =>
    monoFlag (stronger w _)
end Circuit.TwoWeights
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
