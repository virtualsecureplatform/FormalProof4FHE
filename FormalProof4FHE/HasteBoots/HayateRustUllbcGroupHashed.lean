module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGroupLeafArgs

@[expose] public section
/-!
# Bind the worker's digest vector to the table_hashes receipt
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGroupHashed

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
abbrev Run (eval : Eval) (p : Local) (orders : Order S) (read : Read) (env : Handler S)
    (cleanup : Dispose) (fuel depth : Nat) :=
  block (handlerFor eval p orders read env cleanup fuel depth) cleanup worker

structure Rooted (base : Heap) (l : Layout) (k : Nat) (mem : Heap) : Prop
    extends Context base l k mem where
  root : mem (.localSlot 6) = .pointer (l.shift.root k) none

def rooted (l : Layout) (k : Nat) :=
  inputs l k ++ [(6,Datum.pointer (l.shift.root k) none)]

theorem Rooted.install (ctx : Rooted base l k mem) : edit mem (rooted l k) = mem := by
  rw [rooted,edit,List.foldl_append]
  change replace (edit mem (inputs l k)) (.localSlot 6) _ = _
  rw [ctx.toContext.install,overwrite ctx.root]

theorem Rooted.put (ctx : Rooted base l k mem) (m : Heap)
    (im : Mirror base m)
    (h₁ : m (.localSlot 1) = .pointer l.shift.table none)
    (h₂ : m (.localSlot 2) = .pointer l.shift.queries (some l.nq))
    (h₃ : m (.localSlot 3) = .bits l.depth)
    (h₄ : m (.localSlot 4) = .bits l.width)
    (h₅ : m (.localSlot 5) = .bits k)
    (h₆ : m (.localSlot 6) = .pointer (l.shift.root k) none) : Rooted base l k m :=
  ⟨ctx.toContext.put _ im h₁ h₂ h₃ h₄ h₅,h₆⟩
/-- A successful continuation forces this specific child invocation
    to return its complete vector to slot 15. -/
theorem hashed (safe : SafeDrop cleanup) (quiet : Quiet eval)
    (sel : Selected base l k members mem)
    (ran : Run eval p orders read env cleanup fuel depth hashes mem s = some r)
    (next : later worker r.pc r.heap) :
    r.pc = some 6 ∧ ∃ ds after,
      r.receipt = some ⟨after,request l k members.length,⟨result ds,[]⟩⟩ ∧
      Mirror base after ∧ ds.length = l.nq % 2^64 ∧ each read ds ∧
      (∃ n post, depth = n+1 ∧ Frame (library (helpers eval p) orders read env)
        cleanup fuel n tableLeaves.id s after (l.shift.leaves k members.length)
          post ⟨result ds,[]⟩ r.state) ∧
      Rooted base l k r.heap ∧ r.heap (.localSlot 15) = result ds := by
  obtain ⟨old,image,rfl⟩ := sel.slots
  obtain ⟨cur,dest,body,called,last⟩ := completed ran
  rw [reborrowed] at body
  cases body
  have term : hashes.exit = .call hashCall 6 5 := rfl
  rw [term,call] at called
  obtain ⟨pc,dst⟩ := Prod.mk.inj (Option.some.inj last)
  rw [← dst,← pc] at next
  have site : primary (siteHooks worker hashes.number) = some ⟨1,0,8⟩ := rfl
  have entry : target worker ⟨1,0,8⟩ = .body tableLeaves.id := rfl
  obtain ⟨req,after,n,post,changed,ans,args,ret⟩ :=
    at_site top (source_mem (i := worker) (j := 4) rfl) term site entry called
  rw [values] at args
  cases args
  have accepted : success (dest (.localSlot 15)) = true := next
  rw [assigned (d := 15) (by rfl) ret.assigned] at accepted
  obtain ⟨ds,_,eq,len,each₀⟩ := HayateRustUllbcLeafLength.returned
    safe quiet (read := read) ret.frame accepted
    (show (request l k members.length).values[4]? =
      some (.pointer l.shift.queries (some l.nq)) from rfl)
  subst ans
  have kept := held_image image l k members.length
  refine ⟨pc.symm,ds,_,ret.record,kept,len,each₀,⟨n,post,ret.lower,ret.frame⟩,?_⟩
  have effects := ret.updates
  cases effects
  have write₀ : replace (transferredArgs old l k members.length) (.localSlot 15)
      (result ds) = dest := Option.some.inj ret.assigned
  rw [← dst,← write₀]
  exact ⟨⟨⟨sel.loaded,Layout.updated kept _ _,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,rfl⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGroupHashed
