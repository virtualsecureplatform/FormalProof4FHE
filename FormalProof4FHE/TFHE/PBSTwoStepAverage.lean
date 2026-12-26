module
public import FormalProof4FHE.TFHE.PBSTwoStepTrial
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.TwoStep
open Double Triple.Dormant Fiber Minor
set_option exponentiation.threshold 20000
open Merge (Key Frame follow advanceState)
open Stride (floor4 coarse)
variable (t : Twiddles) (k : Secret) (r : RowWords)
variable (R : RingTape) (x y : Cipher) (W : SwitchMasks)
local notation "S" => secret k

theorem move_mean (d e : Direction) (F : SwitchMasks → ℝ) :
    (𝔼 V, F V) = 𝔼 V, 𝔼 u, 𝔼 v, F (moved V d e u v) := by
  rw [Mosaic.swap]
  have he (u v : Vector) :
      (𝔼 V, F (moved V d e u v)) = 𝔼 V, F V :=
    Fintype.expect_equiv ((Equiv.addRight (move d (step u))).trans
      (Equiv.addRight (move e (step v)))) _ F (fun _ => rfl)
  simp only [he,Fintype.expect_const]

theorem arg_mean (F : Vector → Vector → ℝ) :
    (𝔼 u, 𝔼 v, F (arg k r R x W u) (arg k r R y W v)) = 𝔼 u, 𝔼 v, F u v := by
  refine Fintype.expect_equiv (Equiv.addLeft (floor4 (readout S r R x W))) _ _ fun u => ?_
  exact Fintype.expect_equiv (Equiv.addLeft (floor4 (readout S r R y W))) _ _ (fun _ => rfl)

def rankTwo (x y : Cipher) := active x ∧ active y ∧ ¬multiple x y

theorem reduction :
    (𝔼 W, flag (rankTwo x y ∧ rigid t k r R x y W)) ≤
      𝔼 W, 𝔼 u, 𝔼 v, ∑ c, flag (matchesAt t k r R x y W c u v) := by
  by_cases h : rankTwo x y
  · obtain ⟨d,e,he⟩ := Minor.split x y h.1 h.2.1 h.2.2
    rw [move_mean d e]
    apply Finset.expect_le_expect
    intro V _
    conv_rhs => rw [←arg_mean k r R x y V]
    refine Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun v _ =>
      le_trans ?_ (union_flags _)
    exact monoFlag fun hs => detects t k r R x y V he h.1 h.2.1 u v hs.2
  simp only [h,false_and,flag_false not_false,Fintype.expect_const]
  exact Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ =>
    Finset.expect_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => flag_nonneg _
end Circuit.TwoStep
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
