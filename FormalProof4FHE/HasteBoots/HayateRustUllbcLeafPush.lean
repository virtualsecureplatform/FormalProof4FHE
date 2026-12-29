module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcLeafHashed

@[expose] public section
/-!
# Follow the two-phase push and the bounded cursor increment
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcLeafPush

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
open HayateRustUllbcLeafHashArgs
open HayateRustUllbcLeafHashed
open HayateRustUllbcLeafBorrow (pushCall)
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
def preparedPush (mem : Heap) (ds : List Output) (z : Output) :=
  edit mem [(19,vector ds),(43,ticket),(44,digest z),(53,.vacant),(51,.vacant),
    (47,.vacant),(46,.vacant),(45,.vacant)]

def movedPush (mem : Heap) (ds : List Output) (z : Output) :=
  edit (preparedPush mem ds z) [(43,.vacant),(44,.vacant)]

theorem pushed (c : Cursor base l k ds mem) (tmp : mem (.localSlot 22) = .vector row)
    (ptr : mem (.localSlot 43) = ticket) (hash : mem (.localSlot 44) = digest z)
    (ran : Run eval p orders read env cleanup fuel depth (raw 41) mem s = some r) :
    r.pc = some 42 ∧ Cursor base l k (ds ++ [z]) r.heap ∧
      r.heap (.localSlot 22) = .vector row := by
  let initial := edit mem [(19,vector ds),(43,ticket),(44,digest z)]
  have eq : initial = mem := by
    simp only [initial,edit,List.foldl_cons,List.foldl_nil]
    rw [overwrite c.hashes,overwrite ptr,overwrite hash]
  have prepared : (raw 41).body.foldlM step mem = some (preparedPush mem ds z) := by
    conv => lhs; rw [← eq]
    rfl
  obtain ⟨_,out,body,called,last⟩ := completed ran
  rw [prepared] at body
  cases body
  have term : (raw 41).exit = .call pushCall 42 22 := rfl
  rw [term,call] at called
  obtain ⟨go,heap⟩ := Prod.mk.inj (Option.some.inj last)
  obtain ⟨req,after,ans,changed,args,op,fx,wrote,_⟩ :=
    HayateRustUllbcVectors.executed top (source_mem (i := method) (j := 41) rfl)
      term (show HayateRustUllbcVectorSites.raw pushCall.func = some (706,.push) from rfl) called
  have expected : prepare (preparedPush mem ds z) pushCall =
      some (⟨pushCall,.direct 706,[ticket,digest z]⟩,movedPush mem ds z) := rfl
  rw [expected] at args
  cases args
  change HayateRustUllbcVectors.eval _ .push [ticket,digest z] = some ans at op
  obtain ⟨xs,get,_,_,rfl⟩ := HayateRustUllbcVectors.push_iff.mp op
  have held : HayateRustUllbcLeafSlots.owner.load (movedPush mem ds z) = some (vector ds) := rfl
  cases Datum.vector.inj (Option.some.inj (held.symm.trans get))
  cases fx
  cases wrote
  rw [← heap]
  refine ⟨go.symm,⟨c.keep _ ?_ c.context c.columns c.heights c.mode
    c.queries c.width c.members,c.bound,?_,c.index⟩,tmp⟩
  · intro root
    refine Eq.trans ?_ (c.image root)
    cases root <;> rfl
  · rw [vector,List.map_append]
    rfl
theorem incremented (c : Cursor base l k ds mem) (tmp : mem (.localSlot 22) = .vector row)
    (lt : k < l.ids.length)
    (ran : block h cleanup method (raw 42) mem s = some r) :
    r.pc = some 20 ∧ Cursor base l (k+1) ds r.heap ∧ r.heap (.localSlot 22) = .vector row := by
  rw [← c.saved_eq] at ran
  cases ran
  refine ⟨rfl,⟨c.keep _ ?_ rfl rfl rfl rfl rfl rfl rfl,lt,rfl,?_⟩,tmp⟩
  · intro root
    refine Eq.trans ?_ (c.image root)
    cases root <;> rfl
  · exact congrArg Datum.bits
      (HayateRustUllbcLeafCounter.nonwrapping (Nat.lt_of_le_of_lt lt c.valid.small))
theorem packed (safe : SafeDrop cleanup) (c : Cursor base l k ds mem)
    (ran : block h cleanup method (raw 26) mem s = some r) :
    r.pc = some 29 ∧ r.heap (.localSlot 0) = result ds := by
  have val := HayateRustUllbcLeafBorrow.finished safe ran
  rw [c.hashes] at val
  obtain ⟨_,_,_,_,last⟩ := completed ran
  have term : (raw 26).exit = .drop (.slot 22 2095) 344 29 16 := rfl
  rw [term,leave] at last
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp last
  exact ⟨(Prod.mk.inj (Option.some.inj eq)).1.symm,val⟩

theorem done (get : mem (.localSlot 0) = result ds)
    (ran : block h cleanup method (raw 29) mem s = some r) :
    r.pc = none ∧ r.heap (.localSlot 0) = result ds := by
  rw [← overwrite get] at ran
  cases ran
  exact ⟨rfl,rfl⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcLeafPush
