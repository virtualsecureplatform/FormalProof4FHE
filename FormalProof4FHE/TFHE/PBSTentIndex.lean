module
public import FormalProof4FHE.TFHE.PBSTentAverage
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Tent
open Double Triple.Dormant Fiber Smooth Rectangle
open Slope (Delta height)

def index (n : ℤ) : Delta := ⟨(n%16384).toNat,by norm_num;omega⟩

theorem congr (n : ℤ) : n ≡ (index n).val [ZMOD 16384] := by
  norm_num [index,Int.ModEq]
  omega

theorem distinct (d : Delta) (u : ℤ) (hu : u = 1 ∨ u = -1) :
    d ≠ index (d.val+u) := by
  intro h
  have hh := congrArg Fin.val h
  simp only [index] at hh
  omega

theorem nearby (d : Delta) (u : ℤ) (hu : u = 1 ∨ u = -1) :
    height 6 d.val ≤ 2 * height 6 (index (d.val+u)).val := by
  rw [←Slope.congruent 6 _ _ (congr (d.val+u))]
  rcases hu with rfl|rfl
  · exact (Slope.adjacent 6 d.val).1
  rw [←sub_eq_add_neg]
  simpa using (Slope.adjacent 6 ((d.val:ℤ)-1)).2

def res (d : Delta) (x : ℤ) := centered (x - d.val * 262144)

theorem near (d : Delta) (z u : ℤ)
    (hz : -306688 ≤ z ∧ z ≤ 306688) (hu : u = 1 ∨ u = -1) :
    res (index (d.val+u)) (z+d.val*262144) = z-u*262144 := by
  refine (wrap _ _ ?_).trans (small _ (by omega))
  have hh := Int.ModEq.mul_right' (c := 262144) (congr (d.val+u))
  norm_num [Int.ModEq] at hh ⊢
  omega

theorem flank (z : ℤ) :
    ∃ u : ℤ, (u = 1 ∨ u = -1) ∧
      4 * (284416-(z.natAbs:ℤ)) + 2*(tri 22272 z:ℤ) ≤
        2*(fee z:ℤ) + fee (z-u*262144) := by
  rcases le_total 0 z with h|h
  · refine ⟨1,Or.inl rfl,?_⟩
    rw [show (z.natAbs:ℤ) = z by omega,one_mul]
    exact local_fee z h
  refine ⟨-1,Or.inr rfl,?_⟩
  have hh := local_fee (-z) (by omega)
  rw [show (z.natAbs:ℤ) = -z by omega,show z-(-1)*262144 = -(-z-262144) by ring,even]
  rw [even,show tri 22272 (-z) = tri 22272 z by simp [tri]] at hh
  exact hh
end Circuit.Tent
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
