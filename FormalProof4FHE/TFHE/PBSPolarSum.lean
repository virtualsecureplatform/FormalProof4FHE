module
public import FormalProof4FHE.TFHE.PBSPolarDigit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Polar
open Triple.Dormant
open Merge (Frame Key maskOf)
variable (s : Setup stock)

def dot (u : Vector) := ∑ i, selector (s.key i) * lift u i
def residue (u : Vector) := ∑ i, roundingError (lift u i) 5
def rank (u : Vector) := Peak.total (code s u)

theorem bound (u : Vector) : rank s u ≤ 19530 := by
  unfold rank Peak.total
  have h (i) : (code s u i).val ≤ 31 := Nat.le_of_lt_succ (code s u i).isLt
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]

theorem scalar (b : Bool) (u v : Z)
    (h : (u.val+16)/32 = (v.val+16)/32) :
    ((digit b u).val:ℤ) - (digit b v).val =
      2 * (selector b * u.val - selector b * v.val) -
        (roundingError u.val 5 - roundingError v.val 5) := by
  cases b <;> norm_num [digit,selector,roundingError,halfStep] <;> omega
end Circuit.Polar
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
