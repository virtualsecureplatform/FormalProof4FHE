module
public import FormalProof4FHE.TFHE.PBSLevelSixCertificate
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
variable {n : ℕ} (rows : RowLaws stock) (bits : Fin (n+1) → Bool) (t : Twiddles)
variable (os : List Op)
open Sparse (issued)
set_option exponentiation.threshold 18000
local notation "G" => os.length
local notation "op" => ((0,0) : Op)
local notation "L" => os.reverse

theorem shrinks {v : ℕ} (cs : Fin v → Cipher) :
    heavy cs → Arc.heavy cs := by
  exact fun hh => lt_of_lt_of_le hh (Finset.sum_le_sum_of_subset_of_nonneg (subset cs)
    (fun q _ _ => inv_nonneg.mpr (Quarter.scale_pos q).le))

theorem improves : risk rows bits t os ≤ Arc.risk rows bits t os :=
  Hybrid.mean_le rows fun _ => Finset.expect_le_expect fun _ _ =>
    monoFlag fun h => ⟨h.1,shrinks _ h.2⟩
end Circuit.LevelSix
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
