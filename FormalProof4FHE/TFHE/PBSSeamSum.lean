module
public import FormalProof4FHE.TFHE.PBSSeamTrace
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Seam
open Double Triple.Dormant
variable (s : Setup stock) {u v : Vector}

def center (u : Vector) (i : RoundIdx) : ℤ :=
  (((u i).val + 16) % 65536 : ℕ) - (16:ℤ)

def phase (u : Vector) := ∑ i, selector (s.key i) * center u i

theorem congruent (u : Vector) : phase s u ≡ Polar.dot s u [ZMOD 65536] := by
  refine sum_modEq fun i => Int.ModEq.mul_left _ ?_
  simp only [center,lift,Nat.cast_add,Nat.cast_ofNat,Int.natCast_emod,Int.ModEq]
  omega

theorem inject (h : bins u = bins v) (he : Polar.code s u = Polar.code s v) : u = v := by
  funext i
  apply Fin.ext
  have hh := congrArg Fin.val (congrFun he i)
  have hp := congrArg Fin.val (congrFun h i)
  have hu := (u i).isLt
  have hv := (v i).isLt
  simp only [bins] at hp
  simp only [Polar.code,Polar.digit] at hh
  split at hh <;> omega

theorem relation (h : bins u = bins v) :
    (Polar.rank s u:ℤ) - Polar.rank s v = 2 * (phase s u - phase s v) - (Polar.residue u - Polar.residue v) := by
  simp only [Polar.rank,Peak.total,Nat.cast_sum,phase,Polar.residue,←Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := congrArg Fin.val (congrFun h i)
  simp only [bins] at he
  simp only [center,lift,Polar.code]
  cases s.key i <;> norm_num [Polar.digit,selector,roundingError,halfStep] <;> omega
end Circuit.Seam
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
