module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildDigit

@[expose] public section
/-! Carry propagation over exactly four 64-bit words. Both the
returned word and the final overflow are retained. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

namespace Build
open NativeFields (goldilocksModulus)
open ConcreteNTTLimbArithmetic (radix Limb)
open ConcreteNTTU256Mul64 (Word multiply)
open ConcreteNTTU256Mul128 (Wide)
open ConcreteNTTDiv64Initialization (State)
open Source.Code (Entry Path Total)

def digit : Action
  | 886,[x,y,c] => adc x y c
  | 863,[x,y,c] => mulCarry x y c
  | _,_ => none

def fullPlus (x y : V) := (Code.evaluate (Code.plain digit) Code.fullPlus 5 [x,y]).map pack
def wideTimes (x y : V) := (Code.evaluate (Code.plain digit) Code.wideTimes 5 [x,y]).map pack

theorem fullPlus_eq (x : Word) (y : Word) :
    fullPlus (digits x) (digits y) =
      some (.pair (digits (ConcreteNTTU256Add.add x y).1) (.flag (ConcreteNTTU256Add.add x y).2)) := by
  let vm := Code.plain digit
  let p := Code.fullPlus
  let xs := [digits x,digits y]
  let m0 := Code.args xs ()
  let c1 := ConcreteNTTLimbAdd.adc x.x0 y.x0 false
  let u0 := (Entry.mk 0 [] ()).before vm p m0.slots 0
  let m1 := u0.write 11 (.pair (limb c1.1) (.flag c1.2))
  have h1 : Code.invoke vm p 1 xs () = .atBlock 2 m1 := by
    change Code.resume 11 2 ((adc (limb x.x0) (limb y.x0) (.flag false)).map (·,u0)) = _
    rw [adc_eq]
    rfl
  let c2 := ConcreteNTTLimbAdd.adc x.x1 y.x1 c1.2
  let u1 := (Entry.mk 2 [] ()).before vm p m1.slots 0
  let m2 := u1.write 19 (.pair (limb c2.1) (.flag c2.2))
  have h2 : Code.invoke vm p 2 xs () = .atBlock 4 m2 := by
    rw [Code.invoke_add _ _ 1 1,h1]
    change Code.resume 19 4 ((adc (limb x.x1) (limb y.x1) (.flag c1.2)).map (·,u1)) = _
    rw [adc_eq]
    rfl
  let c3 := ConcreteNTTLimbAdd.adc x.x2 y.x2 c2.2
  let u2 := (Entry.mk 4 [] ()).before vm p m2.slots 0
  let m3 := u2.write 27 (.pair (limb c3.1) (.flag c3.2))
  have h3 : Code.invoke vm p 3 xs () = .atBlock 6 m3 := by
    rw [Code.invoke_add _ _ 2 1,h2]
    change Code.resume 27 6 ((adc (limb x.x2) (limb y.x2) (.flag c2.2)).map (·,u2)) = _
    rw [adc_eq]
    rfl
  let c4 := ConcreteNTTLimbAdd.adc x.x3 y.x3 c3.2
  let u3 := (Entry.mk 6 [] ()).before vm p m3.slots 0
  let m4 := u3.write 35 (.pair (limb c4.1) (.flag c4.2))
  have h4 : Code.invoke vm p 4 xs () = .atBlock 8 m4 := by
    rw [Code.invoke_add _ _ 3 1,h3]
    change Code.resume 35 8 ((adc (limb x.x3) (limb y.x3) (.flag c3.2)).map (·,u3)) = _
    rw [adc_eq]
    rfl
  rw [fullPlus,Code.evaluate,Code.eval,Code.invoke_add _ _ 4 1,h4]
  rfl

theorem wideTimes_eq (x : Word) (y : Limb) :
    wideTimes (digits x) (limb y) =
      some (.pair (digits (multiply x y).1) (limb (multiply x y).2)) := by
  let vm := Code.plain digit
  let p := Code.wideTimes
  let xs := [digits x,limb y]
  let m0 := Code.args xs ()
  let c1 := ConcreteNTTLimbArithmetic.mulCarry x.x0 y 0
  let u0 := (Entry.mk 0 [] ()).before vm p m0.slots 0
  let m1 := u0.write 10 (.pair (limb c1.1) (limb c1.2))
  have h1 : Code.invoke vm p 1 xs () = .atBlock 2 m1 := by
    change Code.resume 10 2 ((mulCarry (limb x.x0) (limb y) (limb 0)).map (·,u0)) = _
    rw [mulCarry_eq]
    rfl
  let c2 := ConcreteNTTLimbArithmetic.mulCarry x.x1 y c1.2
  let u1 := (Entry.mk 2 [] ()).before vm p m1.slots 0
  let m2 := u1.write 18 (.pair (limb c2.1) (limb c2.2))
  have h2 : Code.invoke vm p 2 xs () = .atBlock 4 m2 := by
    rw [Code.invoke_add _ _ 1 1,h1]
    change Code.resume 18 4 ((mulCarry (limb x.x1) (limb y) (limb c1.2)).map (·,u1)) = _
    rw [mulCarry_eq]
    rfl
  let c3 := ConcreteNTTLimbArithmetic.mulCarry x.x2 y c2.2
  let u2 := (Entry.mk 4 [] ()).before vm p m2.slots 0
  let m3 := u2.write 26 (.pair (limb c3.1) (limb c3.2))
  have h3 : Code.invoke vm p 3 xs () = .atBlock 6 m3 := by
    rw [Code.invoke_add _ _ 2 1,h2]
    change Code.resume 26 6 ((mulCarry (limb x.x2) (limb y) (limb c2.2)).map (·,u2)) = _
    rw [mulCarry_eq]
    rfl
  let c4 := ConcreteNTTLimbArithmetic.mulCarry x.x3 y c3.2
  let u3 := (Entry.mk 6 [] ()).before vm p m3.slots 0
  let m4 := u3.write 34 (.pair (limb c4.1) (limb c4.2))
  have h4 : Code.invoke vm p 4 xs () = .atBlock 8 m4 := by
    rw [Code.invoke_add _ _ 3 1,h3]
    change Code.resume 34 8 ((mulCarry (limb x.x3) (limb y) (limb c3.2)).map (·,u3)) = _
    rw [mulCarry_eq]
    rfl
  rw [wideTimes,Code.evaluate,Code.eval,Code.invoke_add _ _ 4 1,h4]
  rfl

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
