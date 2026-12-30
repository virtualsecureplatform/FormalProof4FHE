module
public import FormalProof4FHE.HasteBoots.HayateSwitchCoeffScale

@[expose] public section
/-! Track the field_to_array convention. Constants occupy coefficient
zero and the other five words are zero. The first basis vector is
one in the specified Goldilocks extension. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Arithmetic
open NativeFields NativeFieldRepresentation NativeGoldArithmetic
open HayateGoldSix (K)
open HayateGoldSix.Lazy
open Wire (Sextic value sextic value_sextic)

namespace Coeff
open Source.Code (Entry Path Total)

def lift (x : GoldWord) : Sextic := fun j => if j = 0 then x else 0

def constCall (op : Words.Ops) (id : ℕ) (xs : List V) : Option V :=
  match id,xs with
  | 160,[] => some (gold op.one.val)
  | 198,[] => some (gold op.zero.val)
  | 196,[x] => some (row (op.row (readWord x)))
  | _,_ => none

def constant (one : Bool) :=
  Code.evaluate (Code.plain (constCall Words.source)) (if one then Code.fieldOne else Code.fieldZero) 3 []

theorem lift_value (x : GoldWord) :
    value (lift x) = algebraMap Goldilocks K (goldValue x) := by
  have unit : HayateGoldSix.basis 0 = 1 := by
    rw [HayateGoldSix.basis_power,Fin.val_zero,pow_zero]
  apply HayateGoldSix.basis.equivFun.injective
  rw [value,LinearEquiv.apply_symm_apply,show algebraMap Goldilocks K (goldValue x) =
    goldValue x • HayateGoldSix.basis 0 by rw [unit,Algebra.smul_def,mul_one],
    map_smul]
  funext j
  rw [Pi.smul_apply,smul_eq_mul,lift,HayateGoldSix.basis.equivFun_self]
  by_cases e : j = 0
  · rw [ite_eq_left e,ite_eq_left (by simp [e]),mul_one]
    rfl
  · rw [ite_eq_right e,ite_eq_right (by simpa only [eq_comm] using e),mul_zero]
    rfl

theorem zero_run : constant false = some (ext (row (lift 0))) := by
  rw [constant,Words.source_eq]
  change some (Cell.data 0 _) = some (Cell.data 0 _)
  congr 2
  funext j
  cases j <;> rfl

theorem one_run : constant true = some (ext (row (lift 1))) := by
  rw [constant,Words.source_eq]
  change some (Cell.data 0 _) = some (Cell.data 0 _)
  congr 2
  funext j
  cases j <;> rfl

theorem zero_value : (constant false).map result = some 0 := by
  rw [zero_run,Option.map_some]
  change some (value (unpackRow (row _))) = _
  rw [Dot.read_row,lift_value,show goldValue 0 = 0 by rfl,map_zero]

theorem one_value : (constant true).map result = some 1 := by
  rw [one_run,Option.map_some]
  change some (value (unpackRow (row _))) = _
  rw [Dot.read_row,lift_value,show goldValue 1 = 1 by rfl,map_one]

end Coeff

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
