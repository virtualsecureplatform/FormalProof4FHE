module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcLeafRow

@[expose] public section
/-!
# Recover the row buffer and all hash_table_block operands at the private call
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcLeafHashArgs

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
open HayateRustUllbcLeafLayout
open HayateRustUllbcLeafStart
open HayateRustUllbcLeafCounts
open HayateRustUllbcLeafBuffers
open HayateRustUllbcLeafPosition
open HayateRustUllbcLeafJoinArgs
open HayateRustUllbcLeafJoin
open HayateRustUllbcLeafPick
open HayateRustUllbcLeafRow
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
variable {l : Layout}
def hashCall : Invocation :=
  ⟨.slot 44 1221,.direct 3340 "pcs::whir::hash_table_block",
    [.move (.slot 45 2098),.move (.slot 46 3082),.move (.slot 47 827),
      .move (.slot 51 827),.move (.slot 53 20574)]⟩

def request (l : Layout) (index len : Nat) : Request :=
  ⟨hashCall,.direct 3340,l.hashArgs index len⟩

def params (l : Layout) (index len : Nat) : List (Nat × Datum) :=
  [(45,.bits l.mode),(46,.pointer l.shift.context none),(47,.bits index),
    (51,.bits l.nm),(54,.pointer Layout.buffer (some len))]

def beforeHash (mem : Heap) (l : Layout) (index len : Nat) :=
  edit (edit mem (params l index len)) [(53,.pointer Layout.buffer (some len)),(55,.vacant)]

def afterHash (mem : Heap) (l : Layout) (index len : Nat) :=
  edit (beforeHash mem l index len)
    [(45,.vacant),(46,.vacant),(47,.vacant),(51,.vacant),(53,.vacant)]

theorem prepared_hash (c : Picked base l k ds row index mem)
    (got : mem (.localSlot 54) = .pointer Layout.buffer (some row.length)) :
    (raw 40).body.foldlM step mem = some (beforeHash mem l index row.length) := by
  let m := edit mem (params l index row.length)
  have e : m = mem := by
    simp only [m,edit,params,List.foldl_cons,List.foldl_nil]
    rw [overwrite c.lift,overwrite c.root,overwrite c.loaded,overwrite c.count,overwrite got]
  have arg := reborrow (mem := m) (dst := 53) (dest := 20574) (ty := 19207)
    (inner := 2201) (word := 827) (src := 54)
    (show m (.localSlot 54) = .pointer Layout.buffer (some row.length) from rfl)
  conv => lhs; rw [← e]
  change (step m (.assign (.slot 53 20574) (.ref .shared (.deref (.slot 54 19207) 2201)
    (.copy (.metadata (.slot 54 19207) 827))))).bind _ = _
  rw [arg]
  rfl

theorem hash_args (mem : Heap) (l : Layout) (index len : Nat) :
    prepare (beforeHash mem l index len) hashCall =
      some (request l index len,afterHash mem l index len) := rfl
def ReceiptOf (base : Heap) (l : Layout) (row : List Datum) (index : Nat)
    (z : Output) (ev : Option Receipt) :=
  ∃ after, Mirror base after ∧
    (Address.slice Layout.buffer row.length).load after = some (.array row) ∧
    ev = some ⟨after,request l index row.length,⟨digest z,[]⟩⟩

theorem contents (c : Picked base l k ds row index mem) :
    (Address.slice Layout.buffer row.length).load (afterHash mem l index row.length) =
      some (.array row) := by
  rw [Address.load]
  have get : Layout.buffer.load (afterHash mem l index row.length) = some (.vector row) := by
    change (mem (.localSlot 22)).present = _
    rw [c.joined]
    rfl
  rw [get]
  change (if row.length ≤ row.length then some (Datum.array (row.take row.length)) else none) = _
  simp
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcLeafHashArgs
