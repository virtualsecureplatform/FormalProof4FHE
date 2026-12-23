module
public import FormalProof4FHE.TFHE.PBSCapacityLaw
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Fine
open Triple.Dormant Energy

/-- The 64 translations inside a digit interval start 256 units
apart at level zero. Higher digit levels have still larger spacing. -/
def offsetAt (r : Fin 3) (u : Bin) : ℤ := 256 * 64^r.val * u.val

def shifted (x : ℤ) (r : Fin 3) (u : Bin) := x + offsetAt r u

/-- The extreme perturbations can cross a boundary only in this cell. -/
def edge (x : ℤ) (r : Fin 3) (u : Bin) :=
  16384 * (64:ℤ)^r.val - 68 ≤
    (shifted x r u + 16384 * Tail.offset 6 3 + 8192 - 34) % (16384 * (64:ℤ)^r.val)

instance decEdge (x : ℤ) (r : Fin 3) (u : Bin) : Decidable (edge x r u) := by
  unfold edge
  infer_instance

set_option maxHeartbeats 800000 in
theorem at_most_one (x : ℤ) (r : Fin 3) (u v : Bin) (hu : edge x r u)
    (hv : edge x r v) : u = v := by
  apply Fin.ext
  fin_cases r <;> norm_num [edge,shifted,offsetAt,halfStep,Tail.offset] at hu hv <;> omega

theorem bin_eq (x : ℤ) (r : Fin 3) (y : Bin) :
    ((bin x r y).val:ℤ) = (signedDigit 6 3 x r + 32 + y.val) % 64 := by
  change (((((signedDigit 6 3 x r + 32 : ℤ) : Bin) + y).val : ℕ) : ℤ) = _
  rw [Fin.val_add, Fin.val_intCast, Int.natCast_emod, Int.natCast_add,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
  norm_num [Int.add_emod]

set_option maxHeartbeats 1200000 in
theorem interior (x v δ : ℤ) (r : Fin 3) (u y : Bin) (hd : |δ| ≤ 34)
    (hv : v ≡ shifted x r u + 128 * (128 * (64:ℤ)^r.val * y.val) + δ [ZMOD 2^32])
    (h : ¬ edge x r u) :
    signedDigit 6 3 v r = (bin (shifted x r u) r y).val - (32:ℤ) := by
  rw [bin_eq]
  rw [abs_le] at hd
  fin_cases r <;> norm_num [Int.ModEq,edge,signedDigit,Tail.digit,halfStep,Tail.offset] at hv h ⊢ <;> omega

end Fine
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
