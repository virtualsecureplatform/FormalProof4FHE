module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcLeafPick

@[expose] public section
/-!
# Read the member count and borrow exactly the freshly joined row
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcLeafRow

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
structure Picked (base : Heap) (l : Layout) (k : Nat) (ds : List Output)
    (row : List Datum) (key : Nat) (mem : Heap) : Prop extends Picking base l k ds row mem where
  loaded : mem (.localSlot 47) = .bits key
  count : mem (.localSlot 51) = .bits l.nm

theorem picked (c : Picking base l k ds row mem)
    (pos : mem (.localSlot 48) = .bits k)
    (hit : l.ids[k]? = some index)
    (ran : block h cleanup method (raw 36) mem s = some r) :
    r.pc = some 38 ∧ Picked base l k ds row index r.heap := by
  let m := edit mem [(47,.bits index),(51,.vacant),(52,.vacant)]
  have arg := reborrow (mem := m) (dst := 52) (dest := 69449) (ty := 56190)
    (inner := 30708) (word := 827) (src := 7) c.members
  have body : (raw 36).body.foldlM step mem =
      some (replace m (.localSlot 52) (.pointer l.shift.members (some l.nm))) := by
    change (step mem (.assign (.slot 47 827) (.use (.copy element) true))).bind _ = _
    rw [query_step c.toContext pos hit]
    change (step m (.assign (.slot 52 69449) (.ref .shared (.deref (.slot 7 56190) 30708)
      (.copy (.metadata (.slot 7 56190) 827))))).bind _ = _
    rw [arg]
    rfl
  rw [block,body] at ran
  cases ran
  refine ⟨rfl,⟨⟨c.keep_inputs _ ?_ c.context c.columns c.heights c.mode
    c.queries c.width c.members c.hashes c.index,c.joined,c.borrow,c.lift,c.root⟩,rfl,rfl⟩⟩
  intro root
  refine Eq.trans ?_ (c.image root)
  cases root <;> rfl
def derefRow : Invocation :=
  ⟨.slot 54 19207,.direct 84 "alloc::vec::impl::deref",[.move (.slot 55 20576)]⟩

def beforeDeref (mem : Heap) :=
  edit mem [(52,.vacant),(53,.vacant),(54,.vacant),(55,.vacant),(56,.vacant),
    (56,.pointer Layout.buffer none),(55,.pointer Layout.buffer none)]

theorem deref (c : Picked base l k ds row index mem)
    (ran : Run eval p orders read env cleanup fuel depth (raw 38) mem s = some r) :
    r.pc = some 40 ∧ Picked base l k ds row index r.heap ∧
      r.heap (.localSlot 54) = .pointer Layout.buffer (some row.length) ∧ row.length < 2^64 := by
  let after := replace (beforeDeref mem) (.localSlot 55) .vacant
  let req : Request := ⟨derefRow,.direct 84,[.pointer Layout.buffer none]⟩
  have term : (raw 38).exit = .call derefRow 40 22 := rfl
  have args : prepare (beforeDeref mem) derefRow = some (req,after) := rfl
  obtain ⟨go,reply,op,eq,_⟩ := vector_read (i := 38) (op := .deref) (d := 84)
    (dst := 54) (ty := 19207) rfl rfl term rfl rfl rfl args ran
  change HayateRustUllbcVectors.borrowed after Layout.buffer = some reply at op
  obtain ⟨xs,get,len,rfl⟩ := HayateRustUllbcVectors.borrowed_iff.mp op
  have got : Layout.buffer.load after = some (.vector row) := by
    change (mem (.localSlot 22)).present = _
    rw [c.joined]
    rfl
  cases Datum.vector.inj (Option.some.inj (got.symm.trans get))
  rw [eq]
  refine ⟨go,⟨⟨c.keep_inputs _ ?_ c.context c.columns c.heights c.mode
    c.queries c.width c.members c.hashes c.index,c.joined,c.borrow,c.lift,c.root⟩,
    c.loaded,c.count⟩,rfl,len⟩
  intro root
  refine Eq.trans ?_ (c.image root)
  cases root <;> rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcLeafRow
