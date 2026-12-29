module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcLeafBuffers

@[expose] public section
/-!
# Track both loop buffers and the usize cursor across the leaf loop test
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcLeafPosition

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
structure Cursor (base : Heap) (l : Layout) (k : Nat) (ds : List Output)
    (mem : Heap) : Prop extends Context base l mem where
  bound : k ≤ l.ids.length
  hashes : mem (.localSlot 19) = vector ds
  index : mem (.localSlot 23) = .bits k

def saved (mem : Heap) (l : Layout) (k : Nat) (ds : List Output) :=
  edit (edit mem l.params) [(19,vector ds),(23,.bits k)]

theorem Cursor.saved_eq (c : Cursor base l k ds mem) : saved mem l k ds = mem := by
  rw [saved,c.ready]
  simp only [edit,List.foldl_cons,List.foldl_nil]
  rw [overwrite c.hashes,overwrite c.index]

theorem Cursor.small (c : Cursor base l k ds mem) : k < 2^64 :=
  Nat.lt_of_le_of_lt c.bound c.valid.small

theorem Cursor.keep_inputs (c : Cursor base l k ds mem) (out : Heap)
    (im : Mirror base out)
    (h₁ : out (.localSlot 1) = .pointer l.shift.context none)
    (h₂ : out (.localSlot 2) = .pointer l.shift.columns (some l.nc))
    (h₃ : out (.localSlot 3) = .pointer l.shift.heights (some l.nh))
    (h₄ : out (.localSlot 4) = .bits l.mode)
    (h₅ : out (.localSlot 5) = .pointer l.shift.queries (some l.ids.length))
    (h₆ : out (.localSlot 6) = .bits l.width)
    (h₇ : out (.localSlot 7) = .pointer l.shift.members (some l.nm))
    (h₈ : out (.localSlot 19) = vector ds) (h₉ : out (.localSlot 23) = .bits k) :
    Cursor base l k ds out :=
  ⟨c.keep _ im h₁ h₂ h₃ h₄ h₅ h₆ h₇,c.bound,h₈,h₉⟩

theorem initialized (ctx : Context base l mem)
    (empty : mem (.localSlot 19) = vector []) (fresh : mem (.localSlot 22) = .vector [])
    (ran : block h cleanup method (raw 17) mem s = some r) :
    r.pc = some 20 ∧ Cursor base l 0 [] r.heap ∧ r.heap (.localSlot 22) = .vector [] := by
  cases ran
  refine ⟨rfl,⟨ctx.keep _ ?_ ctx.context ctx.columns ctx.heights ctx.mode
    ctx.queries ctx.width ctx.members,Nat.zero_le _,empty,rfl⟩,fresh⟩
  intro root
  refine Eq.trans ?_ (ctx.image root)
  cases root <;> rfl
theorem measured (c : Cursor base l k ds mem) (tmp : mem (.localSlot 22) = .vector scratch)
    (ran : block h cleanup method (raw 20) mem s = some r) :
    r.pc = some 23 ∧ Cursor base l k ds r.heap ∧ r.heap (.localSlot 22) = .vector scratch ∧
      r.heap (.localSlot 25) = .bits k ∧ r.heap (.localSlot 26) = .bits l.ids.length := by
  change block h cleanup method HayateRustUllbcLeafCount.measure mem s = some r at ran
  rw [block,HayateRustUllbcLeafCounter.measuring c.index c.queries] at ran
  cases ran
  refine ⟨rfl,c.keep_inputs _ ?_ c.context c.columns c.heights c.mode
    c.queries c.width c.members c.hashes c.index,tmp,rfl,rfl⟩
  intro root
  refine Eq.trans ?_ (c.image root)
  cases root <;> rfl

theorem tested (c : Cursor base l k ds mem) (tmp : mem (.localSlot 22) = .vector scratch)
    (x : mem (.localSlot 25) = .bits k) (y : mem (.localSlot 26) = .bits l.ids.length)
    (ran : block h cleanup method (raw 23) mem s = some r) :
    r.pc = some (if k < l.ids.length then 25 else 26) ∧ Cursor base l k ds r.heap ∧
      r.heap (.localSlot 22) = .vector scratch := by
  have cmp := HayateRustUllbcLeafCounter.comparing x y
  change block h cleanup method HayateRustUllbcLeafCount.test mem s = some r at ran
  rw [block,cmp,flag,HayateRustUllbcMerkleTests.word_lt c.small c.valid.small] at ran
  by_cases lt : k < l.ids.length
  · rw [decide_eq_true lt] at ran
    cases ran
    rw [ite_eq_left lt]
    refine ⟨rfl,c.keep_inputs _ ?_ c.context c.columns c.heights c.mode
    c.queries c.width c.members c.hashes c.index,tmp⟩
    intro root
    refine Eq.trans ?_ (c.image root)
    cases root <;> rfl
  rw [decide_eq_false lt] at ran
  cases ran
  rw [ite_eq_right lt]
  refine ⟨rfl,c.keep_inputs _ ?_ c.context c.columns c.heights c.mode
    c.queries c.width c.members c.hashes c.index,tmp⟩
  intro root
  refine Eq.trans ?_ (c.image root)
  cases root <;> rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcLeafPosition
