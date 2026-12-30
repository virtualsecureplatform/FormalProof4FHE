module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcLeafHashArgs

@[expose] public section
/-!
# Tie the private hash receipt to the digest consumed by the next push
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcLeafHashed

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
/-- The digest passed to push is precisely the successful child return
    attached to the observed operands, with no mutable writeback. -/
theorem hashed (safe : SafeDrop cleanup) (c : Picked base l k ds row index mem)
    (got : mem (.localSlot 54) = .pointer Layout.buffer (some row.length))
    (ran : Run eval p orders read env cleanup fuel depth (raw 40) mem s = some r) :
    r.pc = some 41 ∧ Cursor base l k ds r.heap ∧ r.heap (.localSlot 22) = .vector row ∧
      r.heap (.localSlot 43) = ticket ∧ ∃ z, r.heap (.localSlot 44) = digest z ∧
      ReceiptOf base l row index z r.receipt := by
  obtain ⟨_,out,body,called,last⟩ := completed ran
  rw [prepared_hash c got] at body
  cases body
  have term : (raw 40).exit = .call hashCall 41 22 := rfl
  rw [term,call] at called
  obtain ⟨pc,heap⟩ := Prod.mk.inj (Option.some.inj last)
  have mark : primary (siteHooks method (raw 40).number) = some ⟨1,0,80⟩ := rfl
  have child : target method ⟨1,0,80⟩ = .body tableBlock.id := rfl
  obtain ⟨req,after,n,post,changed,ans,args,ret⟩ :=
    at_site top (source_mem (i := method) (j := 40) rfl) term mark child called
  rw [hash_args] at args
  cases args
  obtain ⟨msg,_,eq⟩ := HayateRustUllbcDigestReturns.returned safe (by decide +kernel) ret.frame
  subst ans
  have im : Mirror base (afterHash mem l index row.length) := by
    intro root
    refine Eq.trans ?_ (c.image root)
    cases root <;> rfl
  have fx := ret.updates
  cases fx
  have wrote : replace (afterHash mem l index row.length) (.localSlot 44)
      (digest (read .shake msg)) = out := Option.some.inj ret.assigned
  rw [← heap,← wrote]
  exact ⟨pc.symm,c.keep_inputs _ (HayateRustUllbcGroupLayout.Layout.updated im _ _)
    c.context c.columns c.heights c.mode c.queries c.width c.members c.hashes c.index,
    c.joined,c.borrow,read .shake msg,rfl,_,im,contents c,ret.record⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcLeafHashed
