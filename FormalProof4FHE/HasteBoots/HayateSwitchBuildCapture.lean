module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildTwiddleReturn

@[expose] public section
/-! The mutable FnMut capture receives the root before the
is_none test. Keep both outputs and propagate a failed search distinctly. -/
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

namespace Capture
open ConcreteNTTInitializedRootConstruction (construct)
open ConcreteNTTWordSquareRoot (Outcome)

def ops : Action
  | 934,[d,k] => Root.find d k
  | 963,[.data 0 _] => some (.flag true)
  | 963,[.data 1 _] => some (.flag false)
  | _,_ => none

def vm := Code.plain ops
def p := Code.rootTest

def args (d n : V) : List V := [triple (Code.borrow p) d n,.absent]

def invoke (d n old : V) : Option (V × V) :=
  (Code.mutate vm p 2 (args d n) old ()).map (fun z => (z.1,z.2.1))

def result : Outcome → Option (V × V)
  | .root x => some (.flag false,.present (.word x))
  | .noRoot => some (.flag true,.absent)
  | .assertionFailure => none

attribute [local irreducible] Root.find

theorem invoke_eq (n : ℕ) (old : V) (r : Outcome)
    (h : Root.find (divisor gold) (.word ((2*n)%2^64)) = answer r) :
    invoke (divisor gold) (.word n) old = result r := by
  let xs := Code.external p (args (divisor gold) (.word n)) old
  let m := Code.before vm p 0 xs ()
  have step : Code.invoke vm p 1 xs () =
      Code.resume 3 2 ((Root.find (divisor gold) (.word ((2*n)%2^64))).map (·,m)) := rfl
  rw [invoke,Code.mutate,Code.invoke_add _ _ 1 1,step,h]
  cases r <;> rfl

theorem test (d : ℕ) (hd : d+1 < 64) (old : V) :
    invoke (divisor gold) (.word (2^d)) old = result (construct gold d) := by
  apply invoke_eq
  rw [Twiddle.degree d hd,Root.find_eq d hd]

theorem overflow (old : V) :
    invoke (divisor gold) (.word (2^63)) old = none :=
  invoke_eq _ _ .assertionFailure Root.find_zero

end Capture

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
