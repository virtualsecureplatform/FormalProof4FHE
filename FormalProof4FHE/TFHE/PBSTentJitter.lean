module
public import FormalProof4FHE.TFHE.PBSTentFee
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Tent
open Double Triple.Dormant Fiber Smooth Rectangle
abbrev Jitter := Fin 22272

def distance (i j : ℕ) := ((i:ℤ)-j).natAbs

theorem side (n : ℕ) :
    2 * (∑ i ∈ Finset.range n, distance n i) = n*n+n := by
  rw [Finset.sum_congr rfl (g := fun i => n-i) (fun i hi => by
    have hh := Finset.mem_range.mp hi
    unfold distance
    omega)]
  exact tent_sum n n le_rfl

theorem square (n : ℕ) :
    3 * (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, distance i j) + n = n^3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    simp only [Finset.sum_range_succ,Finset.sum_add_distrib,
      show distance n n = 0 by simp [distance],add_zero]
    have he : (∑ i ∈ Finset.range n, distance i n) = ∑ i ∈ Finset.range n, distance n i :=
      Finset.sum_congr rfl fun i _ => by unfold distance;omega
    rw [he,show (n+1)^3 = n^3 + 3*(n*n+n) + 1 by ring]
    have hs := side n
    omega

def jitter (i j : Jitter) := (j.val:ℤ)-i.val

theorem cells (n : ℕ) :
    3*(∑ i : Fin n, ∑ j : Fin n, distance j.val i.val) ≤ n^3 := by
  rw [Finset.sum_comm]
  have he (i : ℕ) : (∑ j : Fin n, distance i j.val) =
      ∑ j ∈ Finset.range n, distance i j :=
    Fin.sum_univ_eq_sum_range (distance i) _
  simp only [he]
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range n, distance i j)]
  exact (Nat.le_add_right _ _).trans_eq (square n)

theorem average_square (n : ℕ) (hn : 0 < n) :
    3*(𝔼 i : Fin n, 𝔼 j : Fin n, (distance j.val i.val:ℝ)) ≤ n := by
  have he := (Nat.cast_le (α := ℝ)).mpr (cells n)
  push_cast at he
  simp only [Fintype.expect_eq_sum_div_card,←Finset.sum_div,Fintype.card_fin]
  rw [←mul_div_assoc,←mul_div_assoc,div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  exact he.trans_eq (by ring)

theorem width :
    3 * (𝔼 i, 𝔼 j, ((jitter i j).natAbs:ℝ)) ≤ 22272 := by
  simpa only [Nat.cast_ofNat,distance,jitter,Jitter] using average_square 22272 (by decide)

theorem zero : (𝔼 i, 𝔼 j, (jitter i j:ℝ)) = 0 := by
  simp only [jitter,Int.cast_sub,Int.cast_natCast,Finset.expect_sub_distrib,Fintype.expect_const,
    sub_self]
end Circuit.Tent
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
