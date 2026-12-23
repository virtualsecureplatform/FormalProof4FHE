module
public import FormalProof4FHE.TFHE.PBSScalarInput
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

variable (f : Frame → ℝ)

theorem slide (m : Inputs 1) :
    (𝔼 v, pay t b d k f (Polar.move m v)) =
    flag (ActiveKey (secret k.1)) *
      rowValue t d k f (start t b k m, Merge.intended b 0) := by
  rw [rowValue,Finset.mul_expect]
  apply Fintype.expect_equiv (Equiv.addLeft (Polar.observed b κ m))
  intro v
  unfold pay
  simp only [live,moves,Equiv.coe_addLeft,←mul_assoc]
  by_cases ha : ActiveKey (secret k.1)
  · rw [flag_true ha,one_mul,and_iff_right ha]
  simp only [ha,false_and,flag_false not_false,zero_mul]

theorem masks (e : Fin 1 → Word) :
    (𝔼 m, pay t b d k f (m,e)) =
      𝔼 m, flag (ActiveKey (secret k.1)) *
        rowValue t d k f (start t b k (m,e), Merge.intended b 0) := by
  have hp (v : Vector) : (𝔼 m, pay t b d k f (Polar.move (m,e) v)) =
      𝔼 m, pay t b d k f (m,e) :=
    Fintype.expect_equiv (Polar.slide v) _ _ (fun _ => rfl)
  simp only [← slide t b d k f (_,e)]
  rw [Finset.expect_comm]
  simp only [hp,Fintype.expect_const]
end Circuit.Scalar
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
