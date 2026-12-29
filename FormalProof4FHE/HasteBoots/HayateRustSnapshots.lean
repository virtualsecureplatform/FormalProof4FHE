module
public import FormalProof4FHE.HasteBoots.HayateRustAssignments
public import FormalProof4FHE.HasteBoots.HayateRustAvailable

@[expose] public section
/-!
# Single assignment of monitored call results in the normal Rust control flow
-/
namespace FormalProof4FHE.HasteBoots.HayateRustSnapshots

open HayateRustMir HayateRustCalls HayateRustLocals HayateRustAssignments
open HayateRustRun HayateRustOperands HayateRustDataFlow
open HayateRustAvailable (Log)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024


abbrev Entries := Nat → Nat

/-- Reads are local. Only the destination of a monitored call can
    use its immediate return. No unresolved merge occurs at runtime. -/
def simple : Term → Bool
  | .ret _ | .select .. | .binary .common _ _ => false
  | .field _ t | .less t _ | .unary _ t => simple t
  | .binary _ t u => simple t && simple u
  | _ => true

def okArgs (p : HayateRustAssignments.Program) (r : SiteRef) :=
  (p.operands r.point).all simple

def canWrite (p : HayateRustAssignments.Program) (m : Method) (bits : Nat) (r : SiteRef) :=
  okArgs p r && (!(m.sites r.letter).once || !bits.testBit r.letter)

def repeated (p : HayateRustAssignments.Program) (m : Method) : Option SiteRef → Bool
  | some worker => okArgs p worker && !(m.sites worker.letter).once
  | none => true

def safe (p : HayateRustAssignments.Program) (m : Method) (bits : Nat) : Instruction → Bool
  | .visit r => canWrite p m bits r
  | .invoke r _ _ worker => canWrite p m bits r && repeated p m worker
  | _ => true

def advance (m : Method) (bits : Nat) : Instruction → Nat
  | .visit r | .invoke r .. => push m bits r.letter
  | _ => bits

/-- A non-Result call projects to a visit immediately followed by a
    destination write. Result calls have a single instruction. -/
def pending (m : Method) : Instruction → Option Nat
  | .visit r => if (m.sites r.letter).once then some r.letter else none
  | _ => none

def destination (m : Method) (prev : Option Nat) : Instruction → Option Nat
  | .put .. => prev
  | .invoke r .. => if (m.sites r.letter).once then some r.letter else none
  | _ => none

def correct (slot : Option Nat) : Option Term → Bool
  | none => true
  | some (.ret i) => slot == some i
  | some t => simple t

def inspect (p : HayateRustAssignments.Program) (m : Method) (b : Nat) :
    Nat → List Instruction → Nat → Option Nat → Bool × Nat
  | _, [], bits, _ => (true,bits)
  | i, op :: rest, bits, prev =>
    let more := inspect p m b (i+1) rest (advance m bits op) (pending m op)
    (safe p m bits op && correct (destination m prev op) (p.write b i) && more.1,more.2)

def next (ents : Entries) (bits pc : Nat) :=
  pc == 0 || subset bits (ents pc)

def finish (p : HayateRustAssignments.Program) (m : Method) (ents : Entries)
    (bits : Nat) : Destinations → Bool
  | .stop => true
  | .goto pc => next ents bits pc
  | .choose arms => arms.all fun a =>
    match a.marker with
    | none => next ents bits a.dst
    | some r => canWrite p m bits r && next ents (push m bits r.letter) a.dst

/-- Every normal successor contributes, including edges following a
    failed call. A later success cannot replace a failed result. -/
def valid (p : HayateRustAssignments.Program) (m : Method) (ents : Entries) :=
  m.tests.all (fun g => simple (p.probe g.src)) &&
  m.blocks.all fun b =>
    let v := inspect p m b.number 0 b.instructions (ents (b.number+1)) none
    v.1 && finish p m ents v.2 (b.endOp.exits m.checked)
end
end FormalProof4FHE.HasteBoots.HayateRustSnapshots
