module
public import FormalProof4FHE.HasteBoots.HayateRustSwitches
public import FormalProof4FHE.HasteBoots.HayateRustValueReads

@[expose] public section
/-!
# Producing control tags from the same cells as data
-/
namespace FormalProof4FHE.HasteBoots.HayateRustRegisterView

open HayateRustMir HayateRustCalls HayateRustLocals HayateRustAssignments
open HayateRustRun HayateRustOperands HayateRustDataFlow
open HayateRustAvailable (Log)
open HayateRustSnapshots HayateRustCells
open HayateRustFrozen
open HayateRustValueReads
open HayateRustSwitches
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α : Type}
/-- The tag of a tracked Boolean or discriminant is a view of the
    data cell. Other locals retain an independent Rust register. -/
inductive View
  | separate
  | disc
  | truth
  | presence
  deriving DecidableEq

abbrev Views := Nat → View

def View.project (v : Cell α) (n : Nat) : View → Nat
  | .separate => n
  | .disc => v.value.tag
  | .truth => (v.value.tag == 1).toNat
  | .presence => ((v.unary .liftFlag).value.tag == 1).toNat

def registers (shape : Views) (bank : Bank α) (r : Register) : Register :=
  fun d => (shape d).project ((bank d).getD .hole) (r d)

theorem copied (v : Cell α) (n : Nat) :
    View.project (.present v) n .presence = (Cell.present v).value.tag := rfl

def produces (v : View) : Option Producer → Bool
  | none => true
  | some .tag => decide (v = .disc)
  | some .boolean => decide (v = .truth)
  | some .copyPresence => decide (v = .presence)
  | _ => false

def alias (i : Nat) : Option Term → Bool
  | some (.reg j) | some (.unary .discriminant (.reg j)) => i == j
  | _ => false

def localOk (shape : Views) (d : Nat) (w : Option Term) (src : Option Producer) :
    Rhs → Bool
  | .any =>
    match src with
    | some (.compare ..) => decide (shape d = .separate)
    | _ => produces (shape d) src
  | .tag _ => decide (shape d = .separate) && src.isNone
  | .read i => produces (shape d) src &&
    (decide (shape d = .separate) || (decide (shape d = shape i) && alias i w))

def assignedReturn : Option Term → Bool
  | some (.ret _) => true
  | _ => false

def computedTest : Option Term → Bool
  | some (.binary .unequal x y) => HayateRustSnapshots.simple x && HayateRustSnapshots.simple y
  | _ => false

def called (v : View) (w : Option Term) (how : Poll) : Option Producer → Bool
  | none => decide (v = .separate)
  | some .negative =>
    match how with
    | .expectFalse => decide (v = .separate) && assignedReturn w
    | _ => false
  | some .boolean =>
    match how with
    | .expectTrue => decide (v = .truth) && assignedReturn w
    | .expectFalse => decide (v = .truth) && computedTest w
    | _ => false
  | _ => false

def one (shape : Views) (w : Option Term) (src : Option Producer) : Instruction → Bool
  | .put d v => localOk shape d w src v
  | .invoke _ d how _ => called (shape d) w how src
  | _ => true

def scan (shape : Views) (p : HayateRustAssignments.Program) (code : MethodCode) (b : Nat) :
    Nat → List Instruction → Bool
  | _, [] => true
  | i, op :: rest => one shape (p.write b i) (code.write b i) op &&
    scan shape p code b (i+1) rest

def valid (shape : Views) (p : HayateRustAssignments.Program) (code : MethodCode) (m : Method) :=
  m.blocks.all fun b => scan shape p code b.number 0 b.instructions
end
end FormalProof4FHE.HasteBoots.HayateRustRegisterView
