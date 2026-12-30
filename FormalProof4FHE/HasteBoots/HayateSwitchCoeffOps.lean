module
public import FormalProof4FHE.HasteBoots.HayateSwitchCoeffConst
public import FormalProof4FHE.HasteBoots.HayateSwitchCoeffAssign

@[expose] public section
/-! Bundle the source field operations used by projected verifier
frames. Each operation has a successful execution on every input.
The defaults used to convert options to total functions are unreachable. -/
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

def binary (set minus : Bool) (x y : K) :=
  let a := sextic x
  let b := sextic y
  if set then write (assignBody minus) (ext (row a)) (ext (row b)) else sum minus (both a b)

def scaleOp (set : Bool) (x : K) (y : Goldilocks) :=
  let a := ext (row (sextic x))
  let b := gold (Wire.gold y).val
  if set then write Code.fieldScaleAssign a b else scale [a,b]

theorem binary_eq (set minus : Bool) (x y : K) :
    (binary set minus x y).map result = some (if minus then x-y else x+y) := by
  cases set <;> simp only [binary,Bool.false_eq_true,ite_false,ite_true,
    write_sum_value,sum_value,value_sextic]

theorem scale_eq (set : Bool) (x : K) (y : Goldilocks) :
    (scaleOp set x y).map result = some (x * algebraMap Goldilocks K y) := by
  have eq : goldValue (Wire.gold y) = y := Wire.gold_eq y
  cases set <;> simp only [scaleOp,Bool.false_eq_true,ite_false,ite_true,
    write_scale_value,scale_value,value_sextic,eq]

structure Ops where
  zero : K
  one : K
  add : K → K → K
  sub : K → K → K
  mul : K → K → K
  scale : K → Goldilocks → K
  addAssign : K → K → K
  subAssign : K → K → K
  mulAssign : K → K → K
  scaleAssign : K → Goldilocks → K

def spec : Ops :=
  ⟨0,1,(· + ·),(· - ·),(· * ·),(fun x y => x * algebraMap Goldilocks K y),
   (· + ·),(· - ·),(· * ·),(fun x y => x * algebraMap Goldilocks K y)⟩

def source : Ops :=
  ⟨((constant false).map result).getD 0,
   ((constant true).map result).getD 0,
   fun x y => ((binary false false x y).map result).getD 0,
   fun x y => ((binary false true x y).map result).getD 0,
   times,
   fun x y => ((scaleOp false x y).map result).getD 0,
   fun x y => ((binary true false x y).map result).getD 0,
   fun x y => ((binary true true x y).map result).getD 0,
   timesAssign,
   fun x y => ((scaleOp true x y).map result).getD 0⟩

theorem source_eq : source = spec := by
  simp only [source,spec,zero_value,one_value,binary_eq,scale_eq,times_eq,timesAssign_eq,
    Bool.false_eq_true,ite_false,ite_true,Option.getD_some]

end Coeff

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
