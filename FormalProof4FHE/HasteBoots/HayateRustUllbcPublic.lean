module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcExecute
public import FormalProof4FHE.HasteBoots.HayateRustPrepared

@[expose] public section
/-!
# Frame layout for the four prepared verifiers and their wrappers
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPublic

open HayateRustUllbc HayateRustUllbcHeap
open HayateRustUllbcCall (Service)
open HayateRustUllbcExit (Dispose)
open HayateRustUllbcConditions (source)
open HayateRustUllbcFrame (Image enter)
open HayateRustCalls (Call)
open HayateRustAccepted (Surface)
open HayateRustPrepared (demo prepared)
open HayateRustSource (sourceBody)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α : Type} {s : Surface} {a : Call α} {i fuel : Nat}
/-- Fields below the references forwarded by the eight public entry
    points. They may contain arbitrary data, including further pointers.
    The four allocations for the entry objects are distinct. -/
structure Input where
  bundle : List Datum
  verifier : List Datum
  parameters : Datum
  direct : List Datum
  rows : List Datum
  inputs : List Datum
  gates : List Datum
  outputGates : List Datum
  outputs : List Datum
  proof : List Datum
  global : Nat → Datum
  extra : Nat → Datum

def pointer (index : Nat) (len : Option Nat := none) : Datum :=
  .pointer (.root (.allocation index)) len

def Input.ready (x : Input) : Datum :=
  .data 13 none [pointer 1,.data 50 none [.data 4 none x.verifier,x.parameters]]

def proofType : Surface → Nat
  | .direct16 => 7
  | .batch16 => 14
  | .nand17 => 15
  | .wired17 => 17

def Input.statement (x : Input) : Surface → Datum
  | .direct16 => .data 6 none x.direct
  | .batch16 | .nand17 => .array x.rows
  | .wired17 => .data 16 none
    [.vector x.inputs,.vector x.gates,.vector x.outputGates,.vector x.outputs]

def Input.metadata (x : Input) : Surface → Option Nat
  | .batch16 | .nand17 => some x.rows.length
  | _ => none

def Input.image (x : Input) (s : Surface) : Image where
  argument
    | 0 => pointer 0
    | 1 => pointer 2 (x.metadata s)
    | 2 => pointer 3
    | _ => .vacant
  global := x.global
  allocated
    | 0 => x.ready
    | 1 => .data 0 none x.bundle
    | 2 => x.statement s
    | 3 => .data (proofType s) none x.proof
    | k+4 => x.extra k
def Input.publicArgs (x : Input) (s : Surface) :=
  [x.ready,x.statement s,.data (proofType s) none x.proof]

def Input.verifierArgs (x : Input) (s : Surface) :=
  [.data 0 none x.bundle,.data 4 none x.verifier,x.statement s,.data (proofType s) none x.proof]

def Input.size (x : Input) : Surface → Nat
  | .direct16 => 1
  | .batch16 | .nand17 => x.rows.length
  | .wired17 => x.gates.length

def gateCount (n : Nat) (batch : Bool) :=
  decide (0 < n ∧ n ≤ 1024 ∧ (batch = true → 2 ≤ n))

def Input.valid (x : Input) (s : Surface) :=
  gateCount (x.size s) (decide (s = .batch16))

def deref (mem : Heap) (v : Datum) : Option Datum := do
  (← v.target).load mem

variable {x : Input} {mem : Heap}

theorem arity (s : Surface) :
    (sourceBody (demo s)).arity = 3 ∧ (sourceBody (prepared s)).arity = 3 ∧
    (sourceBody s.id).arity = 4 := by cases s <;> decide +kernel

theorem initialized (s : Surface) (wrapper : Bool) (a : Call α) (x : Input) :
    let i := HayateRustPrepared.entry s wrapper
    enter i a (x.image s) = some (HayateRustUllbcFrame.layout (sourceBody i) a (x.image s)) := by
  cases s <;> cases wrapper <;> rfl

theorem slice (ok : mem (.allocation 2) = .array x.rows) :
    deref mem (pointer 2 (some x.rows.length)) = some (.array x.rows) := by
  simp [deref,pointer,Datum.target,Address.load,ok,Datum.present,Datum.elements]
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPublic
