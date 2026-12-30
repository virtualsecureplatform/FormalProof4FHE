module
public import FormalProof4FHE.HasteBoots.HayateSwitchCompareLoop

@[expose] public section
/-! The array and extension wrappers use exactly the slice loop
above. The result includes early exits, and covers equality of lazy
representations in every coordinate. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Compare
open NativeFields NativeFieldRepresentation
open HayateGoldSix (K)
open Wire (Sextic value sextic)
open Source.Code (Entry Path Total)

def object (x : Sextic) : V := .pair (array x) .empty
def arrays (x y : Sextic) := [array x,array y]
def objects (x y : Sextic) := [object x,object y]
def spec : Test := Code.evaluate (unary 447 slice) Code.arraySpec 2
def arrayEq : Test := Code.evaluate (unary 385 spec) Code.arrayEq 2
def extensionEq : Test := Code.evaluate (unary 278 arrayEq) Code.extensionEq 2
def extensionNe : Test := Code.evaluate (unary 153 extensionEq) Code.extensionNe 2

variable (x y : Sextic)

theorem spec_eq : spec (arrays x y) = some (.flag (decide (value x = value y))) := by
  let u := unary 447 slice
  let m := Code.before u Code.arraySpec 0 (arrays x y) ()
  have step : Code.invoke u Code.arraySpec 1 (arrays x y) () =
      Code.resume 0 2 ((slice (args x y)).map (·,m)) := rfl
  rw [slice_eq] at step
  rw [spec,Code.evaluate,Code.eval,show 2 = 1+1 from rfl,Code.invoke_add,step]
  rfl

theorem arrayEq_eq : arrayEq (arrays x y) = some (.flag (decide (value x = value y))) := by
  let u := unary 385 spec
  let m := Code.before u Code.arrayEq 0 (arrays x y) ()
  have step : Code.invoke u Code.arrayEq 1 (arrays x y) () =
      Code.resume 0 2 ((spec (arrays x y)).map (·,m)) := rfl
  rw [spec_eq] at step
  rw [arrayEq,Code.evaluate,Code.eval,show 2 = 1+1 from rfl,Code.invoke_add,step]
  rfl

theorem extensionEq_eq : extensionEq (objects x y) = some (.flag (decide (value x = value y))) := by
  let u := unary 278 arrayEq
  let m := Code.before u Code.extensionEq 0 (objects x y) ()
  have step : Code.invoke u Code.extensionEq 1 (objects x y) () =
      Code.resume 0 2 ((arrayEq (arrays x y)).map (·,m)) := rfl
  rw [arrayEq_eq] at step
  rw [extensionEq,Code.evaluate,Code.eval,show 2 = 1+1 from rfl,Code.invoke_add,step]
  rfl

theorem extensionNe_eq : extensionNe (objects x y) = some (.flag (decide (value x ≠ value y))) := by
  let u := unary 153 extensionEq
  let m := Code.before u Code.extensionNe 0 (objects x y) ()
  have step : Code.invoke u Code.extensionNe 1 (objects x y) () =
      Code.resume 3 2 ((extensionEq (objects x y)).map (·,m)) := rfl
  rw [extensionEq_eq] at step
  rw [extensionNe,Code.evaluate,Code.eval,show 2 = 1+1 from rfl,Code.invoke_add,step]
  change some (Cell.flag (!decide (value x = value y))) = _
  by_cases h : value x = value y <;> simp [h]

def different (a b : K) := extensionNe (objects (sextic a) (sextic b))

theorem different_eq (a b : K) :
    different a b = some (.flag (decide (a ≠ b))) := by
  rw [different,extensionNe_eq,Wire.value_sextic,Wire.value_sextic]

end Compare
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
