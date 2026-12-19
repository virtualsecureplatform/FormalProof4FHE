module
public import FormalProof4FHE.TFHE.PBSSlopePeak
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Slope
open Double Triple.Dormant Fiber Smooth Rectangle
abbrev Delta := Fin (4^(6+1))

def code (a b : ℤ) : Delta :=
  ⟨(position a b % 16384).toNat,by norm_num;omega⟩

theorem residue (a b : ℤ) : position a b ≡ (code a b).val [ZMOD 4^7] := by
  norm_num [code,Int.ModEq]
  omega

theorem size (a b : ℤ) : Fintype.card (Pieces a b) ≤ height 6 (code a b).val :=
  (pieces a b).trans_eq (congruent 6 _ _ (residue a b))

def area (n : ℕ) := ∑ j : Fin (4^(n+1)), height n j.val

theorem sum_all (n : ℕ) : area n * 3^n ≤ 10 * 28^n := by
  rw [area,Fin.sum_univ_eq_sum_range (fun i : ℕ => height n i),mul_comm]
  exact series n

theorem number : area 6 ≤ 6610292 := by
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 3^6)).mpr (sum_all 6)
end Circuit.Slope
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
