module
public import FormalProof4FHE.TFHE.PBSTwoWeightsCharge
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
variable (s : Setup stock) (x : Errors stock) (i : RoundIdx)
variable (r : Cipher × Vector) (z : ColumnLaw.Cell)
local notation "F" => ColumnLaw.see s x i r

def gain (k : Z) := max 1 (1-w.val + 16*w.val * ‖chi k-1‖)

theorem lower (k : Z) : 1 ≤ gain w k := le_max_left _ _

theorem interpolated (k v : Z) :
    gain w k * ‖piece (fun a => F a = z) k v‖ ≤ charge w s x i r z := by
  by_cases hz : z ∈ Finset.univ.image F
  · have he := Harmonic.mass (fun a => F a = z) k v
    have hd := Harmonic.endpoint _ k v (Harmonic.consecutive s x i r z)
    have hu := Chord.mass_le s x i r z
    have hn := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr w.property.2)
    rw [charge,flag_true hz,gain,max_mul_of_nonneg _ _ (norm_nonneg _)]
    exact max_le (by linarith only [he,mul_le_mul_of_nonneg_left hu w.property.1])
      (by linarith only [hn,mul_le_mul_of_nonneg_left hd w.property.1])
  have hn (a) : F a ≠ z := fun h => hz (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,h⟩)
  simpa only [piece,hn,flag_false not_false,Complex.ofReal_zero,mul_zero,
    Fintype.expect_const,norm_zero] using positive w s x i r z
end Circuit.TwoWeights
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
