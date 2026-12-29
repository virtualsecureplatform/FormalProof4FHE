module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcLeafQueries

@[expose] public section
/-!
# Identify the raw RoundTables layout and both child requests of verify_table_group
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGroupLayout

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation End Step Operand Place)
open HayateRustUllbcHeap (Datum Heap Root Address)
open HayateRustUllbcRvalue (step assign evaluate)
open HayateRustUllbcSlotEffects (intact arguments moved body exit)
open HayateRustUllbcReadOnlyCalls (Quiet keeps)
open HayateRustUllbcGuards (separate avoids follow need)
open HayateRustUllbcSeparate (writing taking)
open HayateRustUllbcLength (targets destination)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcGuardTail (SafeDrop dropped later)
open HayateRustUllbcHashState (Output digest Read service Bytes)
open HayateRustUllbcCall (Reply Request prepare prepared)
open HayateRustUllbcExit (Dispose leave)
open HayateRustUllbcDriver (Handler Receipt call invoke block run Next)
open HayateRustUllbcStack (Frame Imports Child handler children)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcLocalLibrary (Local)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcTableServices (Eval helpers)
open HayateRustUllbcReplay (Good completed)
open HayateRustUllbcResultCall (assigned)
open HayateRustUllbcStackReturn (at_site Returned)
open HayateRustUllbcGuardMoves (original transferred)
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcMove (take takeAll)
open HayateRustUllbcDigestReturns (Produced library)
open HayateRustUllbcStore (replace root_eq write)
open HayateRustUllbcVectorSites (raw)
open HayateRustUllbcCallSites (primary)
open HayateRustReturnValues (target)
open HayateRustUllbcGroupSlice (firstBlock flag flag_lt)
open HayateRustUllbcRelocate (value push address map_eq)
open HayateRustUllbcMirror (enter mirror Mirror)
open HayateRustUllbcLeafSlots (result vector each)
open HayateRustUllbcBranchReads (read_slot)
open HayateRustUllbcExit (asserted)
open HayateRustUllbcRvalue (borrow)
open HayateRustUllbcCallbackChild (forwarded)
open HayateRustUllbcCallbackFrame (twice)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k n d u fuel depth gas : Nat} {bb : BasicBlock} {inv : Invocation}
    {s t : S} {mem post after out : Heap} {r : Next S} {pc : Option Nat}
    {a : Reply} {ev : Option Receipt} {xs : List Datum}
    {lib : Imports S} {cleanup : Dispose} {h env : Handler S} {p : Local}
    {orders : Order S} {child : Child S} {read : Read} {e : End} {v : Datum} {z : Output}
variable {eval : Eval} {req : Request} {cur : Heap}
variable {ds : List Output} {msg : Bytes}
variable {addr : Address} {cap len : Nat}
variable {base prior : Heap} {index : Nat}
abbrev worker := tableWorker.id

theorem top : worker < count := by decide +kernel

/-- The two references, the seven fields of RoundTables and the
    scalar parameters. No equality of group and path lengths is assumed. -/
structure Layout where
  table : Address
  extension : Address
  context : Address
  groups : Address
  columns : Address
  paths : Address
  heights : Address
  queries : Address
  ng : Nat
  nc : Nat
  np : Nat
  nh : Nat
  nq : Nat
  mode : Nat
  depth : Nat
  width : Nat

namespace Layout
variable (l : Layout)

def shift : Layout :=
  {l with
    table := address push l.table
    extension := address push l.extension
    context := address push l.context
    groups := address push l.groups
    columns := address push l.columns
    paths := address push l.paths
    heights := address push l.heights
    queries := address push l.queries}

def header : Datum :=
  .data 1108 none [.pointer l.extension none,.pointer l.context none,
    .pointer l.groups (some l.ng),.pointer l.columns (some l.nc),
    .pointer l.paths (some l.np),.pointer l.heights (some l.nh),.bits l.mode]

def params : List Datum :=
  [.pointer l.table none,.pointer l.queries (some l.nq),.bits l.depth,.bits l.width]

def args (k : Nat) := l.params ++ [.bits k]

def group (k : Nat) := Address.element (.slice l.groups l.ng) k
def root (k : Nat) := Address.field (l.group k) (.tuple 2) 0
def members (k : Nat) := Address.field (l.group k) (.tuple 2) 1
def proof (k : Nat) := Address.element (.slice l.paths l.np) k

def leaves (k n : Nat) : List Datum :=
  [.pointer l.context none,.pointer l.columns (some l.nc),.pointer l.heights (some l.nh),
    .bits l.mode,.pointer l.queries (some l.nq),.bits l.width,.pointer (l.members k) (some n)]

def digests := Address.root (.localSlot 13)

def merkle (k n : Nat) : List Datum :=
  [.pointer (l.root k) none,.bits l.depth,.pointer l.queries (some l.nq),
    .pointer digests (some n),.pointer (l.proof k) none]

def Loaded (mem : Heap) := l.table.load mem = some l.header

theorem moved (k : Nat) : forwarded l.params k = l.shift.shift.args k := rfl

theorem relocated (image : Mirror mem after) (loaded : l.Loaded mem) :
    l.shift.Loaded after := by
  unfold Loaded
  change (address push l.table).load after = _
  rw [image.load,show l.table.load mem = _ from loaded]
  rfl

/-- The worker uses its caller's storage for the table. A local
    reassignment cannot shadow any of these addresses. -/
theorem updated (image : Mirror mem after) (d : Nat) (v : Datum) :
    Mirror mem (replace after (.localSlot d) v) := by
  intro r
  refine Eq.trans ?_ (image r)
  cases r <;> rfl

end Layout
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGroupLayout
