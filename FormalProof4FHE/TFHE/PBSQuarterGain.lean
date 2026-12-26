module
public import FormalProof4FHE.TFHE.PBSQuarterCharge
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Quarter
open Double Triple.Dormant Transcript Harmonic
variable {n : ℕ}
open scoped Classical


variable (s : Setup stock) (x : Errors stock) (i : RoundIdx)
variable (r : Cipher × Vector) (z : ColumnLaw.Cell)
local notation "F" => ColumnLaw.see s x i r

def gain (k : Z) := max 1 (7/8 + 2 * ‖chi k-1‖)

theorem lower (k : Z) : 1 ≤ gain k := le_max_left _ _

theorem strong (k : Z) (hk : low k) (hn : k ≠ 0) : 37/10 ≤ gain k :=
  le_trans (by linarith only [amplitude k hk hn]) (le_max_right _ _)

theorem interpolated (k v : Z) :
    gain k * ‖piece (fun a => F a = z) k v‖ ≤ charge s x i r z := by
  by_cases hz : z ∈ Finset.univ.image F
  · have he := Harmonic.mass (fun a => F a = z) k v
    have hd := Harmonic.endpoint _ k v (Harmonic.consecutive s x i r z)
    have hu := Chord.mass_le s x i r z
    rw [charge,flag_true hz,gain,max_mul_of_nonneg _ _ (norm_nonneg _)]
    exact max_le (by linarith only [he,hu]) (by linarith only [he,hd])
  have hn (a) : F a ≠ z := fun h => hz (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,h⟩)
  simpa only [piece,hn,flag_false not_false,Complex.ofReal_zero,mul_zero,
    Fintype.expect_const,norm_zero] using positive s x i r z
end Circuit.Quarter
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
