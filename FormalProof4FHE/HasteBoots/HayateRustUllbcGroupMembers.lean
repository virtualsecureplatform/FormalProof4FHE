module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGroupSelect

@[expose] public section
/-!
# Read the selected group's actual member vector through Vec::deref
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGroupMembers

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
def derefMembers : Invocation :=
  ⟨.slot 23 44726,.direct 836 "alloc::vec::impl::deref",[.move (.slot 24 49979)]⟩

def asking (m : Heap) (l : Layout) (k : Nat) :=
  replace (assembled m l k) (.localSlot 24) .vacant

def withMembers (mem : Heap) (l : Layout) (k n : Nat) :=
  replace (asking mem l k) (.localSlot 23) (.pointer (l.shift.members k) (some n))

theorem ask (mem : Heap) (l : Layout) (k : Nat) :
    prepare (assembled mem l k) derefMembers = some
      (⟨derefMembers,.direct 836,[.pointer (l.shift.members k) none]⟩,asking mem l k) := rfl

theorem borrowed (ctx : Context base l k mem) (ix : mem (.localSlot 9) = .bits k)
    (ran : block (handler (libraryFor (helpers eval p) orders env) cleanup fuel depth)
      cleanup worker select mem s = some r) :
    r.pc = some 4 ∧ ∃ xs, (l.members k).load base = some (.vector xs) ∧
      xs.length < 2^64 ∧ r.heap = withMembers mem l k xs.length := by
  obtain ⟨cur,after,body,called,last⟩ := completed ran
  rw [assembling ctx ix] at body
  cases body
  have term : select.exit = .call derefMembers 4 3 := rfl
  rw [term,call] at called
  obtain ⟨req,after₀,ans,changed,args,op,fx,wrote,_⟩ :=
    HayateRustUllbcVectors.executed top (source_mem (i := worker) (j := 2) rfl) term
      (show raw derefMembers.func = some (836,.deref) from rfl) called
  rw [ask] at args
  cases args
  change HayateRustUllbcVectors.borrowed (asking mem l k) (l.shift.members k) = some ans at op
  obtain ⟨xs,get,len,rfl⟩ := HayateRustUllbcVectors.borrowed_iff.mp op
  have im : Mirror base (asking mem l k) := Layout.updated (assembled_image ctx.image l k) _ _
  have eq := im.load (l.members k)
  change (l.shift.members k).load (asking mem l k) = _ at eq
  rw [eq] at get
  obtain ⟨v,original,eq⟩ := Option.map_eq_some_iff.mp get
  cases v <;> try contradiction
  rename_i ys
  rw [value,map_eq] at eq
  cases eq
  rw [List.length_map] at len
  cases fx
  have pc := Prod.mk.inj (Option.some.inj last)
  refine ⟨pc.1.symm,ys,original,len,?_⟩
  rw [← pc.2,← Option.some.inj wrote,List.length_map]
  rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGroupMembers
