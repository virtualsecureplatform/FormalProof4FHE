module
public import FormalProof4FHE.HasteBoots.HayateRustUnmarked
public import FormalProof4FHE.HasteBoots.HayateRustSource.Receivers
public import FormalProof4FHE.HasteBoots.HayateRustSource.Returns

@[expose] public section
/-!
# Check that observations of a Rust return place agree on every normal path
-/
namespace FormalProof4FHE.HasteBoots.HayateRustReturnCheck

open HayateRustMir HayateRustCalls HayateRustLocals HayateRustAssignments
open HayateRustSource HayateRustCells HayateRustFrozen HayateRustReturnValues
open HayateRustUnmarked (Clear)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α : Type} {a : Call α} {bank : Bank α} {model : Model α}
    {i j k pc : Nat} {ref : SiteRef} {ops : List Instruction} {op : Instruction}
    {b : Block} {v last : Value α} {vs ws : List (Value α)}
/-- Constraints on the return observations in the part of the path still to run.
    `last` means that a following assignment copies the preceding call payload. -/
inductive Need
  | silent
  | register
  | last
  | any
  | reject
  deriving DecidableEq

/-- Candidate block invariants after a direct or forwarded digest write.
    Successor numbers are Rust block numbers plus one. The checker verifies
    these hints against the projected control flow, operands and assignments. -/
def afterDigest : Nat → Need × List Nat
  | 55 => (.silent,[26,27,29,30]) -- profileHash
  | 71 => (.register,[17,18,19]) -- matrixDigest
  | 123 => (.register,[7,10]) -- plainContext
  | 133 => (.register,[5,8]) -- liftContext
  | 138 => (.silent,[3]) -- helper83
  | 142 => (.register,[21,27]) -- plainDigest
  | 146 => (.silent,[3]) -- helper91
  | 147 => (.silent,[10]) -- helper92
  | 148 => (.silent,[3]) -- extensionHash
  | 150 => (.register,[23,27]) -- liftDigest
  | 151 => (.silent,[17,18]) -- internalNode
  | 152 => (.silent,[23,27]) -- helper97
  | 159 => (.silent,[11,45,49,59,60,61]) -- helper104
  | 160 => (.silent,[12,13,16,17,18]) -- helper105
  | 161 => (.silent,[23,27]) -- helper106
  | 162 => (.silent,[23,27]) -- extensionFixed
  | 166 => (.silent,[3]) -- helper111
  | 167 => (.silent,[23,27]) -- helper112
  | 168 => (.silent,[3]) -- helper113
  | 169 => (.silent,[3]) -- helper114
  | 171 => (.silent,[23,27]) -- helper116
  | 172 => (.silent,[23,27]) -- helper117
  | 174 => (.silent,[5,9,11,12]) -- tableBlock
  | _ => (.silent,[])

/-- These return types use the receiver or a local calculation. A
    competing direct write anywhere on a normal path is excluded. -/
def localResult (i : Nat) := returnsUnit i || returnsTranscript i || visitsWhirRounds i

def entry (i pc : Nat) : Need :=
  if pc = 0 ∨ localResult i then .silent else
    let h := afterDigest i
    if h.2.contains pc then h.1 else .any

inductive Origin
  | none
  | digest
  | register
  | zero
  | reject
  deriving DecidableEq

def origin (i : Nat) (ref : SiteRef) : Origin :=
  let ts := (HayateRustSource.registers i).operands ref.point
  if returnsReset i ref.letter || forwardsDigest i ref.letter then
    if ts.all HayateRustUnmarked.term then .digest else .reject
  else match ts with
    | [.unary .result (.reg 0)] => .register
    | [.unary .zeroResult (.reg 0)] => .zero
    | _ => if ts.all HayateRustUnmarked.term then .none else .reject

def quiet (i : Nat) (worker : Option SiteRef) : Bool :=
  worker.all fun ref => origin i ref == .none

def checked (i j k : Nat) (op : Instruction) : Bool :=
  HayateRustUnmarked.safe ((HayateRustSource.registers i).write j k) &&
    match op with
    | .invoke ref _ _ worker => origin i ref == .none && quiet i worker
    | _ => true

def carry (op : Instruction) (write : Option Term) : Need → Need
  | .last => .any
  | .register => match op with
    | .put 0 _ => match write with
      | some (.ret _) => .last
      | _ => .any
    | .invoke _ 0 .. => .any
    | _ => .register
  | other => other

def observe (i : Nat) (ref : SiteRef) (next : Need) : Need :=
  match origin i ref, next with
  | .none, n => carry (.visit ref) none n
  | .digest, .silent | .zero, .silent => .any
  | .digest, .last => if i = profileHash.id then .reject else .any
  | .register, .silent => .register
  | _, _ => .reject

def before (i j k : Nat) (op : Instruction) (next : Need) : Need :=
  if checked i j k op then match op with
    | .visit ref => observe i ref next
    | _ => carry op ((HayateRustSource.registers i).write j k) next
  else .reject

def prior (i j : Nat) : Nat → List Instruction → Need → Need
  | _, [], n => n
  | k, op :: ops, n => before i j k op (prior i j (k+1) ops n)

def Need.permits (required actual : Need) : Bool :=
  actual != .reject && (required == .any || actual == required)

def edge (i : Nat) (b : Block) (pc : Nat) : Bool :=
  (entry i (b.number + 1)).permits (prior i b.number 0 b.instructions (entry i pc))

def valid (i : Nat) (b : Block) : Bool :=
  match b.endOp with
  | .abort => true
  | .ret _ => edge i b 0
  | .jump j | .drop j | .assertOk j | .invoke _ _ j => edge i b (j+1)
  | .bool _ x y r => quiet i r && edge i b (x+1) && edge i b (y+1)
  | .switchInt _ table j =>
    edge i b (j+1) && table.all (fun z => edge i b (z.2+1))

def verified (i : Nat) : Bool :=
  entry i 1 == (if localResult i then .silent else .any) && (methods i).blocks.all (valid i)

set_option maxHeartbeats 250000000 in
set_option maxRecDepth 65000 in
private theorem finite : (List.range 183).all verified = true := by decide +kernel

theorem all (h : i < 183) : verified i = true :=
  List.all_eq_true.mp finite _ (List.mem_range.mpr h)
end
end FormalProof4FHE.HasteBoots.HayateRustReturnCheck
