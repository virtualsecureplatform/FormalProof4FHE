module
public import FormalProof4FHE.TFHE.PBSPolarRelation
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

theorem truncation (x : ℤ) : -1 ≤ x-2*x.tdiv 2 ∧ x-2*x.tdiv 2 ≤ 1 := by
  have h := Int.tmod_add_tdiv_mul x 2
  rcases Int.tmod_two_eq x with h|h|h <;> omega

/-- A cell comparison modulo 2048 allows the two unrounded values
to differ by 31 plus a multiple of 65536. After doubling, the signed
truncations cost at most two more units. The residue sums cannot
reach the next modular copy. -/
theorem scalar_cell (x y c d v : ℤ) (i j : ℕ)
    (h : ((-nearest (x-c.tdiv 2) 5:ℤ) : Fin 2048) =
        ((-nearest (y-d.tdiv 2) 5:ℤ) : Fin 2048))
    (hm : x-y ≡ v [ZMOD 65536]) (hv : (i:ℤ) - j = 2*v - (c-d))
    (hi : i ≤ 19530) (hj : j ≤ 19530) : i ≤ j+64 := by
  have he := congrArg Fin.val h
  rw [Fin.val_intCast,Fin.val_intCast] at he
  norm_num [nearest,halfStep] at he
  have hx := truncation c
  have hy := truncation d
  unfold Int.ModEq at hm
  omega

theorem window {u v : Vector} {x y : ℤ}
    (h : ((-nearest (x-(residue u).tdiv 2) 5:ℤ) : Fin 2048) =
        ((-nearest (y-(residue v).tdiv 2) 5:ℤ) : Fin 2048))
    (ha : Transport.angles u = Transport.angles v)
    (hm : x-y ≡ dot s u - dot s v [ZMOD 65536]) :
    rank s u ≤ rank s v + 64 :=
  scalar_cell x y _ _ _ _ _ h hm (relation s ha) (bound _ _) (bound _ _)
end Circuit.Polar
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
