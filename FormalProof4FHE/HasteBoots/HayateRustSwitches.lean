module
public import FormalProof4FHE.HasteBoots.HayateRustReturnPlace
public import FormalProof4FHE.HasteBoots.HayateRustAssignments

@[expose] public section
/-!
# Register facts sufficient to recover the immutable branch tests
-/
namespace FormalProof4FHE.HasteBoots.HayateRustSwitches

open HayateRustCalls HayateRustMir HayateRustLocals HayateRustAssignments
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024


deriving instance DecidableEq for Unary, Binary, Term

/-- The operation creating the integer used by a branch. The boolean
    comparison reads its sources before writing its destination. -/
inductive Producer
  | tag
  | boolean
  | negative
  | copyPresence
  | compare (x : Term) (n : Nat)
  deriving DecidableEq

inductive Rule
  | tag
  | compare (n : Nat)
  | negative
  deriving DecidableEq

structure Fact where
  slot : Nat
  subject : Term
  rule : Rule
  deriving DecidableEq

def observation (d : Nat) : Producer → Fact
  | .tag => ⟨d,.reg d,.tag⟩
  | .boolean => ⟨d,.reg d,.compare 1⟩
  | .negative => ⟨d,.reg d,.negative⟩
  | .copyPresence => ⟨d,.unary .liftFlag (.reg d),.compare 1⟩
  | .compare x n => ⟨d,x,.compare n⟩

structure MethodCode where
  write : Nat → Nat → Option Producer

/-- The proposed facts are local to each block. They are checked
    against every predecessor, even when a block is in a loop. -/
structure Certificate where
  known : Nat → Option Fact
  status : HayateRustReturnPlace.Table

def survives (d : Nat) : Option Fact → Option Fact
  | none => none
  | some t =>
    if d = t.slot ∨ d ∈ dependencies t.subject then none else some t

def after (op : Instruction) (h : Option Producer) (old : Option Fact) : Option Fact :=
  match output op with
  | none => old
  | some d => match h with
    | none => survives d old
    | some (.compare x k) =>
      if d ∈ dependencies x then none else some (observation d (.compare x k))
    | some src => some (observation d src)

def finish (code : MethodCode) (b : Nat) :
    Nat → List Instruction → Option Fact → Option Fact
  | _, [], fact => fact
  | i, op :: rest, fact =>
    finish code b (i+1) rest (after op (code.write b i) fact)

def agrees (prev : Option Fact) : Option Fact → Bool
  | none => true
  | some f => decide (prev = some f)

def reflects (p : HayateRustAssignments.Program) (a : Arm) (g : Guard) : Option Fact → Bool
  | none => false
  | some t =>
    decide (p.probe g.src = t.subject) && a.slot == t.slot &&
    match t.rule with
    | .tag => g.tags == a.tags && g.positive == a.positive
    | .compare n => a.tags == [0] && g.tags == [n] && g.positive == !a.positive
    | .negative => a.tags == [0] && g.tags == [1] && !g.positive && a.positive

def sound (p : HayateRustAssignments.Program) (m : Method) (k : Certificate) (b : Block)
    (fact : Option Fact) : Destinations → Bool
  | .stop => true
  | .goto dst => agrees fact (k.known dst)
  | .choose arms => arms.all fun a =>
    agrees fact (k.known a.dst) &&
    (k.status a.dst == .dead || (checks m b a.dst).all fun g => reflects p a g fact)

def valid (p : HayateRustAssignments.Program) (m : Method)
    (code : MethodCode) (k : Certificate) :=
  (k.known 1).isNone && HayateRustReturnPlace.valid m k.status &&
  m.blocks.all fun b =>
    let out := finish code b.number 0 b.instructions (k.known (b.number+1))
    sound p m k b out (b.endOp.exits m.checked)
end
end FormalProof4FHE.HasteBoots.HayateRustSwitches
