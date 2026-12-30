module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGroupUnwrap

@[expose] public section
/-!
# Derive the actual digest slice borrowed for check_multi
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGroupDigests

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
open HayateRustUllbcGroupLayout
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcGroupFields
open HayateRustUllbcTableBorrows (reborrow)
open HayateRustUllbcGroupFirst (measured)
open HayateRustUllbcGroupSelect
open HayateRustUllbcGroupMembers (borrowed withMembers)
open HayateRustUllbcGroupMembers (asking)
open HayateRustUllbcGroupLeafArgs
open HayateRustUllbcExit (success)
open HayateRustUllbcLeafSlots (handlerFor)
open HayateRustUllbcGroupHashed
open HayateRustUllbcGroupUnwrap (continued)
open HayateRustUllbcGroupLayout.Layout (digests)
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
variable {l : Layout} {changes : List (Nat × Datum)}
    {ty src dst dest arg f q field inner : Nat} {mode : Bool}
variable {members : List Datum} {ans : Reply} {final changed : Heap}
def derefHashes : Invocation :=
  ⟨.slot 34 85873,.direct 1344 "alloc::vec::impl::deref",[.move (.slot 35 66119)]⟩

def beforeQuery (mem : Heap) (l : Layout) (k : Nat) (ds : List Output) :=
  let m := replace (edit mem (rooted l k)) (.localSlot 13) (vector ds)
  edit m [(23,.vacant),(14,.vacant),(29,.vacant),(30,.vacant),
    (30,.pointer (l.shift.root k) none),(31,.vacant),(31,.bits l.depth),(32,.vacant)]

def toSlice (mem : Heap) (l : Layout) (k : Nat) (ds : List Output) :=
  edit (beforeQuery mem l k ds) [(32,.pointer l.shift.queries (some l.nq)),
    (33,.vacant),(34,.vacant),(35,.vacant),(36,.vacant),
    (36,.pointer digests none),(35,.pointer digests none)]

theorem borrow_args (ctx : Rooted base l k mem) (got : mem (.localSlot 13) = vector ds) :
    collect.body.foldlM step mem = some (toSlice mem l k ds) := by
  let start := replace (edit mem (rooted l k)) (.localSlot 13) (vector ds)
  let m := beforeQuery mem l k ds
  have eq : start = mem := by unfold start; rw [ctx.install,overwrite got]
  have init : (collect.body.take 8).foldlM step mem = some m := by
    conv => lhs; rw [← eq]
    rfl
  have arg := reborrow (dst := 32) (dest := 69449) (ty := 30710) (inner := 30708) (word := 827)
    (show m (.localSlot 2) = .pointer l.shift.queries (some l.nq) from rfl)
  have tail : (collect.body.drop 8).foldlM step m = some (toSlice mem l k ds) := by
    change (step m (.assign (.slot 32 69449) (.ref .shared (.deref (.slot 2 30710) 30708)
      (.copy (.metadata (.slot 2 30710) 827))))).bind _ = _
    rw [arg]
    rfl
  have plan : collect.body = collect.body.take 8 ++ collect.body.drop 8 :=
    (List.take_append_drop ..).symm
  rw [plan,List.foldlM_append,init]
  exact tail

def sliced (mem : Heap) (l : Layout) (k : Nat) (ds : List Output) :=
  replace (replace (toSlice mem l k ds) (.localSlot 35) .vacant)
    (.localSlot 34) (.pointer digests (some ds.length))

theorem asked (mem : Heap) (l : Layout) (k : Nat) (ds : List Output) :
    prepare (toSlice mem l k ds) derefHashes = some
      (⟨derefHashes,.direct 1344,[.pointer digests none]⟩,
        replace (toSlice mem l k ds) (.localSlot 35) .vacant) := rfl
theorem sliced_image (im : Mirror base mem) (l : Layout) (k : Nat) (ds : List Output) :
    Mirror base (sliced mem l k ds) :=
  Layout.updated (Layout.updated (edited (edited
    (Layout.updated (edited im _) _ _) _) _) _ _) _ _

theorem collected (ctx : Rooted base l k mem) (got : mem (.localSlot 13) = vector ds)
    (ran : Run eval p orders read env cleanup fuel depth collect mem s = some r) :
    r.pc = some 16 ∧ r.heap = sliced mem l k ds ∧ ds.length < 2^64 := by
  obtain ⟨cur,dest,body,called,last⟩ := completed ran
  rw [borrow_args ctx got] at body
  cases body
  have term : collect.exit = .call derefHashes 16 15 := rfl
  rw [term,call] at called
  obtain ⟨req,after,ans,changed,args,op,fx,wrote,_⟩ :=
    HayateRustUllbcVectors.executed top (source_mem (i := worker) (j := 12) rfl) term
      (show raw derefHashes.func = some (1344,.deref) from rfl) called
  rw [asked] at args
  cases args
  let m := replace (toSlice mem l k ds) (.localSlot 35) .vacant
  change HayateRustUllbcVectors.borrowed m digests = some ans at op
  obtain ⟨xs,get,len,rfl⟩ := HayateRustUllbcVectors.borrowed_iff.mp op
  have actual : digests.load m = some (vector ds) := rfl
  cases Datum.vector.inj (Option.some.inj (actual.symm.trans get))
  rw [List.length_map] at len
  cases fx
  obtain ⟨pc,heap⟩ := Prod.mk.inj (Option.some.inj last)
  refine ⟨pc.symm,?_,len⟩
  have eq : replace m (.localSlot 34) (.pointer digests (some (ds.map digest).length)) =
      dest := Option.some.inj wrote
  rw [← heap,← eq,List.length_map]
  rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGroupDigests
