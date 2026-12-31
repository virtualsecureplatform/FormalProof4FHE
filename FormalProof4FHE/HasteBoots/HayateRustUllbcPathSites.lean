module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathInvoke
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathScalar
public import FormalProof4FHE.HasteBoots.HayateRustLiveWords
public import FormalProof4FHE.HasteBoots.HayateRustUllbcLength

@[expose] public section
/-!
# Check the live words, branch operands and two event sites of check_multi
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathSites

open HayateRustSource (sourceBody count siteHooks releaseLayout)
open HayateRustUllbc (BasicBlock End Invocation Step Place Operand Value BinOp)
open HayateRustUllbcHeap (Heap Datum Root Address operand)
open HayateRustUllbcMerkleEntry (method raw top)
open HayateRustUllbcStore (replace write store)
open HayateRustUllbcDriver (Handler Next Receipt block)
open HayateRustUllbcExit (Dispose leave)
open HayateRustUllbcCall (Request Reply Service prepare invoke)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcRvalue (step assign evaluate ascribe binary borrow calculate)
open HayateRustUllbcPhases (phases instructions Phase Action)
open HayateRustUllbcBlock (tick act beforeExit)
open HayateRustUllbcSchedule (clear schedule)
open HayateRustUllbcMove (take takeAll original)
open HayateRustUllbcPathWalk (Facts Copied Walk Recorded)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {mem after post out cur : Heap} {bb : BasicBlock} {term : End}
    {x y : Operand} {v w : Datum} {src : Place} {rhs : Value} {st : Step}
    {svc : Service} {ph : Phase} {i j k d t n : Nat} {xs : List Operand}
    {vs : List Datum} {inv : Invocation} {r : Next S} {pc : Option Nat}
    {cleanup : Dispose} {s : S} {h : Handler S}

open HayateRustUllbcPathBits (plain simple)
open HayateRustUllbcPathInvoke (line)
open HayateRustUllbcPathReplies (builtin)
open HayateRustUllbcPathScalar (regular ready)
open HayateRustUllbcProjection (terminator)
open HayateRustUllbcOperations (operation)
open HayateRustUllbcWords (scalar)
open HayateRustSource.Words (Expr)
open HayateRustMir (Instruction Rhs SiteRef)
open HayateRustUllbcLength (targets)
open HayateRustUllbcExit (checked)

def start : Option Nat → List Nat
  | none => []
  | some j => HayateRustWordFlow.entry method (j+1)

def need (bb : BasicBlock) (k : Nat) :=
  HayateRustLiveWords.live method bb.number
    (terminator releaseLayout (siteHooks method bb.number) bb.exit)
    k ((instructions method bb).drop k)

def finish (bb : BasicBlock) := need bb (instructions method bb).length

def subset (xs ys : List Nat) := xs.all ys.contains

def tested (d : Nat) := [6,8,10,18,25,26,29,31,36,38,45,54,58,61,71,83,86,87,92,107,115,118,125,139,144,147,151,154].contains d

/-- A word may be discarded, copied, computed from an extracted expression,
    read from a Rust slot, or produced by the slice emptiness test. -/
inductive Kind
  | gone | copy (d : Nat) | compute (e : Expr) | input | empty
  deriving DecidableEq

def kind (bb : BasicBlock) (k d : Nat) (o : Rhs) : Kind :=
  if (need bb (k+1)).contains d then
    match o with
    | .read r => .copy r
    | _ =>
      if bb.number == 2 && k == 3 then .empty
      else match operation method bb k with
        | some e => .compute e
        | none => .input
  else .gone

def recorded (j k d : Nat) :=
  decide ((j = 20 ∧ k = 0 ∧ d = 22) ∨ (j = 32 ∧ k = 0 ∧ d = 32) ∨
    (j = 69 ∧ k = 1 ∧ d = 75) ∨ (j = 75 ∧ k = 0 ∧ d = 155) ∨
    (j = 92 ∧ k = 0 ∧ d = 93))

def fromLength : Value → Bool
  | .use (.copy (.metadata ..)) _ => true
  | _ => false

def readFrom (r : Nat) : Value → Bool
  | .use x _ => x.direct == some r
  | _ => false

def resultOK (bb : BasicBlock) (k d t : Nat) (v : Value) : Kind → Bool
  | .gone => true
  | .copy r => regular t v && readFrom r v && (need bb k).contains r
  | .compute e => regular t v && decide (scalar t v = some e) && ready (need bb k) e
  | .input => (regular t v && fromLength v) || recorded bb.number k d
  | .empty => false

def callOK (bb : BasicBlock) (k : Nat) (inv : Invocation) : Kind → Bool
  | .gone => true
  | .input => builtin inv
  | .empty => bb.number == 2 && k == 3
  | _ => false

def putOK (bb : BasicBlock) (k d : Nat) (o : Rhs) : Action → Bool
  | .localStep (.live r) => r == d && decide (kind bb k d o = .gone)
  | .localStep (.assign (.slot r t) v) =>
    r == d && simple v && resultOK bb k d t v (kind bb k d o)
  | .invoke inv =>
    inv.dest.direct == some d && line bb.number inv && callOK bb k inv (kind bb k d o)
  | _ => false

def parent : SiteRef := ⟨1,0,206⟩
def marker : SiteRef := ⟨2,0,134⟩

def siteOK (bb : BasicBlock) (k : Nat) (ph : Phase) : Instruction → Bool
  | .put d o =>
    subset ((need bb (k+1)).filter (· != d)) (need bb k) &&
      putOK bb k d o ph.action &&
      match o with
      | .read _ => !(tested d)
      | .any => true
      | _ => false
  | .visit ref =>
    subset (need bb (k+1)) (need bb k) &&
      match ph.action with
      | .inspect _ => decide (bb.number = 103 ∧ k = 16 ∧ ref.letter = 1 ∧ ref.form = 0 ∧ ref.point = 206)
      | .emit => decide (bb.number = 67 ∧ k = 0 ∧ ref.letter = 2 ∧ ref.form = 0 ∧ ref.point = 134)
      | _ => false
  | _ => false

def sites (bb : BasicBlock) :=
  (List.range (instructions method bb).length).all fun k =>
    match (phases method bb)[k]?, (instructions method bb)[k]? with
    | some p, some o => siteOK bb k p o
    | _,_ => false

def exitOK (bb : BasicBlock) :=
  match bb.exit with
  | .bool x .. | .check x .. =>
    plain x && x.direct.any (fun d => tested d && (finish bb).contains d)
  | .switchInt .. => false
  | .drop .. => bb.number == 79 || (finish bb).isEmpty
  | _ => true

def active (j : Nat) := j != 3 && j != 29 && j != 78

def valid (bb : BasicBlock) :=
  !active bb.number ||
  ((match siteHooks method bb.number with | .trailer _ => false | _ => true) &&
    subset (need bb 0) (start (some bb.number)) && exitOK bb &&
    (targets bb.exit).all (fun pc => subset (start pc) (finish bb)) &&
    sites bb)

set_option maxHeartbeats 350000000 in
set_option maxRecDepth 115000 in
theorem checked_sites : (sourceBody method).blocks.all valid = true := by decide +kernel
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathSites
