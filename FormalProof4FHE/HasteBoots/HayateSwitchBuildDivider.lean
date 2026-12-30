module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildRemainder
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildDivide

@[expose] public section
/-! Div64 construction loads the initialized u256 maximum. The
returned record retains both reciprocals and the original divisor. -/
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

open ConcreteNTTDiv64Initialization (buildState one)
open ConcreteNTTU256Division (divide)

def initializeOps : Action
  | 931,[x,y] => divideWide x y
  | 864,[x,y] => fullPlus x (quad y)
  | _,_ => none

def initializeVM (mx : V) : VM :=
  ⟨fun i => if i = 194 then mx else number i,fun i xs m => (initializeOps i xs).map (·,m)⟩

def record (s : V) := triple (s.field 0) (s.field 1) (s.field 2)

def build (x : V) := do
  let mx ← maximum
  (Code.evaluate (initializeVM mx) Code.divNew 5 [x]).map record

theorem build_eq (d : Limb) (valid : 1 < d.val) :
    build (limb d) = some (divisor (buildState d valid)) := by
  obtain ⟨_ | _ | k,fit⟩ := d
  · exact absurd valid (by decide : ¬ 1 < 0)
  · exact absurd valid (by decide : ¬ 1 < 1)
  let d : Limb := ⟨k+2,fit⟩
  let z := ConcreteNTTDiv64Initialization.maximum
  let vm := initializeVM (digits z)
  let xs := [limb d]
  let p := Code.divNew
  have pos : 0 < d.val := lt_trans (by decide : 0 < 1) valid
  let q := divide z d pos
  let a := ConcreteNTTU256Add.add q.1 one
  let m0 := Code.args xs ()
  let u0 := (Entry.mk 0 [] ()).before vm p m0.slots 2
  let m1 := u0.write 12 (.pair (digits q.1) (.word q.2.val))
  have h1 : Code.invoke vm p 3 xs () = .atBlock 6 m1 := by
    change Code.resume 12 6 ((divideWide (digits z) (limb d)).map (·,u0)) = _
    rw [divideWide_eq _ _ pos]
    rfl
  let u1 := (Entry.mk 6 [] ()).before vm p m1.slots 0
  let m2 := u1.write 10 (.pair (digits a.1) (.flag a.2))
  have h2 : Code.invoke vm p 4 xs () = .atBlock 8 m2 := by
    rw [Code.invoke_add _ _ 3 1,h1]
    change Code.resume 10 8 ((fullPlus (digits q.1) (digits one)).map (·,u1)) = _
    rw [fullPlus_eq]
    rfl
  rw [build,maximum_eq,Option.bind_eq_bind,Option.bind_some,
    Code.evaluate,Code.eval,Code.invoke_add _ _ 4 1,h2]
  let r := (buildState d valid).singleReciprocal
  change some (triple (digits a.1) (.wide (r.val % 2^128)) (limb d)) = _
  rw [Nat.mod_eq_of_lt (show r.val < 2^128 from r.isLt)]
  rfl

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
