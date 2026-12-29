module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleQueries

@[expose] public section
/-!
# Retain all table_hashes borrows and both local helper signatures
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcLeafLayout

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
open HayateRustUllbcCallSites (primary)
open HayateRustReturnValues (target)
open HayateRustUllbcGroupSlice (firstBlock flag flag_lt)
open HayateRustUllbcRelocate (value push address map_eq)
open HayateRustUllbcMirror (enter mirror Mirror)
open HayateRustUllbcLeafSlots (result vector each Run handlerFor method top ticket)
open HayateRustUllbcBranchReads (read_slot)
open HayateRustUllbcExit (asserted)
open HayateRustUllbcCallbackChild (forwarded)
open HayateRustUllbcCallbackFrame (twice)
open HayateRustUllbcGroupFields (edit edited)
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcTableBorrows (reborrow)
open HayateRustUllbcExit (success)
open HayateRustUllbcGuardRun (continuation)
open HayateRustUllbcWorkerInputs (producing)
open HayateRustUllbcWorkerLibrary (scheduled)
open HayateRustUllbcLocalLibrary (restrict)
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
variable {ans : Reply} {row scratch : List Datum} {x : Nat}
def raw (j : Nat) := (source method j).getD ⟨j,[],.ret⟩

def checked : Reply := ⟨.data 145 (some 0) [.tuple []],[]⟩

def assembled (row : List Datum) : Reply := ⟨.data 1159 (some 0) [.vector row],[]⟩

/-- The concrete Rust helper semantics establish these properties for
    every operand list. No successful result is required in advance. -/
structure Operations (eval : Eval) : Prop where
  quiet : Quiet eval
  check : ∀ ⦃mem xs r⦄, eval mem .countCheck xs = some r →
    success r.value = true → r = checked
  join : ∀ ⦃mem xs r⦄, eval mem .joinBlocks xs = some r →
    success r.value = true → ∃ row, r = assembled row

structure Layout where
  context : Address
  columns : Address
  heights : Address
  mode : Nat
  queries : Address
  width : Nat
  members : Address
  nc : Nat
  nh : Nat
  ids : List Nat
  nm : Nat

variable {l : Layout}

namespace Layout

variable (l : Layout)

def shift : Layout :=
  {l with
    context := address push l.context, columns := address push l.columns,
    heights := address push l.heights, queries := address push l.queries,
    members := address push l.members}

def args : List Datum :=
  [.pointer l.context none,.pointer l.columns (some l.nc),.pointer l.heights (some l.nh),
    .bits l.mode,.pointer l.queries (some l.ids.length),.bits l.width,.pointer l.members (some l.nm)]

def params : List (Nat × Datum) :=
  [(1,.pointer l.shift.context none),(2,.pointer l.shift.columns (some l.nc)),
    (3,.pointer l.shift.heights (some l.nh)),(4,.bits l.mode),
    (5,.pointer l.shift.queries (some l.ids.length)),(6,.bits l.width),
    (7,.pointer l.shift.members (some l.nm))]

def countArgs : List Datum :=
  [.pointer l.shift.columns (some l.nc),.bits l.mode,.pointer l.shift.members (some l.nm),
    .bits l.ids.length]

def joinArgs (k : Nat) (scratch : List Datum) : List Datum :=
  [.pointer l.shift.columns (some l.nc),.pointer l.shift.heights (some l.nh),
    .bits l.mode,.pointer l.shift.members (some l.nm),.bits k,.bits l.width,.vector scratch]

def buffer := Address.root (.localSlot 22)

def hashArgs (index size : Nat) : List Datum :=
  [.bits l.mode,.pointer l.shift.context none,.bits index,.bits l.nm,.pointer buffer (some size)]

structure Valid (base : Heap) : Prop where
  small : l.ids.length < 2^64
  loaded : (Address.slice l.queries l.ids.length).load base = some (.array (l.ids.map Datum.bits))

def Counted (eval : Eval) (base : Heap) :=
  ∃ after, Mirror base after ∧ eval after .countCheck l.countArgs = some checked

def Joined (eval : Eval) (base : Heap) (k : Nat) (row : List Datum) :=
  ∃ after scratch, Mirror base after ∧ eval after .joinBlocks (l.joinArgs k scratch) =
    some (assembled row)

end Layout
structure Context (base : Heap) (l : Layout) (mem : Heap) : Prop where
  valid : l.Valid base
  image : Mirror base mem
  context : mem (.localSlot 1) = .pointer l.shift.context none
  columns : mem (.localSlot 2) = .pointer l.shift.columns (some l.nc)
  heights : mem (.localSlot 3) = .pointer l.shift.heights (some l.nh)
  mode : mem (.localSlot 4) = .bits l.mode
  queries : mem (.localSlot 5) = .pointer l.shift.queries (some l.ids.length)
  width : mem (.localSlot 6) = .bits l.width
  members : mem (.localSlot 7) = .pointer l.shift.members (some l.nm)

theorem initial (ok : l.Valid base) : Context base l (enter method base l.args) :=
  ⟨ok,mirror _ _ _,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Context.ready (ctx : Context base l mem) : edit mem l.params = mem := by
  simp only [edit,Layout.params,List.foldl_cons,List.foldl_nil]
  rw [overwrite ctx.context,overwrite ctx.columns,overwrite ctx.heights,overwrite ctx.mode,
    overwrite ctx.queries,overwrite ctx.width,overwrite ctx.members]

theorem Context.keep (ctx : Context base l mem) (out : Heap) (im : Mirror base out)
    (h₁ : out (.localSlot 1) = .pointer l.shift.context none)
    (h₂ : out (.localSlot 2) = .pointer l.shift.columns (some l.nc))
    (h₃ : out (.localSlot 3) = .pointer l.shift.heights (some l.nh))
    (h₄ : out (.localSlot 4) = .bits l.mode)
    (h₅ : out (.localSlot 5) = .pointer l.shift.queries (some l.ids.length))
    (h₆ : out (.localSlot 6) = .bits l.width)
    (h₇ : out (.localSlot 7) = .pointer l.shift.members (some l.nm)) :
    Context base l out :=
  ⟨ctx.valid,im,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcLeafLayout
