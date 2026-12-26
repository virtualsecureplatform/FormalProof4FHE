module
public import FormalProof4FHE.TFHE.PBSScalarSigned
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Scalar
open Triple.Dormant Response
open Merge (Key Frame state advanceState result good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
variable (d : ℕ) (k : Response.Fixed) (z : Frame)

local notation "κ" => attach k 0

variable (s : Setup stock) (p : Z)

theorem body (u v : Vector) :
    ((p + changeAt s u none).val : ℤ) - (p + changeAt s v none).val ≡
      Polar.dot s u - Polar.dot s v [ZMOD 65536] := by
  apply CellShift.cast
  rw [Int.cast_sub,Int.cast_sub,Polar.dot_cast,Polar.dot_cast]
  simp only [Int.cast_natCast,Fin.cast_val_eq_self,add_sub_add_left_eq_sub]

theorem point (y : Frame) :
    (𝔼 u, flag (sample s p u = y)) ≤ 311 / Fintype.card Frame := by
  refine le_trans ?_ (Polar.ratio Fintype.card_pos Fintype.card_pos (Polar.scaling _ Peak.numeric))
  refine Polar.subset _ (Polar.code s) Peak.total Peak.interval ?_ ?_
  · exact fun _ _ hu hv => Polar.recover s (congrArg Prod.snd (hu.trans hv.symm))
  intro u v hu hv
  have he := hu.trans hv.symm
  exact Polar.window s (congrArg Prod.fst he) (congrArg Prod.snd he) (body s p u v)

theorem positive_mean (f : Frame → ℝ) :
    (𝔼 u, max (f (sample s p u)) 0) ≤ 311 * 𝔼 y, max (f y) 0 := by
  let g (y : Frame) := max (f y) 0
  have he (u) : g (sample s p u) =
      ∑ y, flag (sample s p u = y) * g y := by
    symm
    classical
    rw [Finset.sum_eq_single (sample s p u)]
    · rw [flag_true rfl,one_mul]
    · intro y _ h
      rw [flag_false (Ne.symm h),zero_mul]
    simp
  change (𝔼 u, g (sample s p u)) ≤ _
  simp only [he,Finset.expect_sum_comm,←Finset.expect_mul]
  refine (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
    (point s p y) (show 0 ≤ g y from le_max_right _ _)).trans_eq ?_
  rw [←Finset.mul_sum,Fintype.expect_eq_sum_div_card]
  unfold g
  ring
end Circuit.Scalar
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
