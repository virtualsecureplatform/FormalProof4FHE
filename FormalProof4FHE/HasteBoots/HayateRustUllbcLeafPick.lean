module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcLeafJoin

@[expose] public section
/-!
# Check the leaf index read while the digest vector is borrowed
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcLeafPick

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
variable {i₀ : Nat}
/-- The two-phase borrow of the destination vector coexists with the
    scratch row and the three scalar or shared hash inputs. -/
structure Picking (base : Heap) (l : Layout) (k : Nat) (ds : List Output)
    (row : List Datum) (mem : Heap) : Prop extends Cursor base l k ds mem where
  joined : mem (.localSlot 22) = .vector row
  borrow : mem (.localSlot 43) = ticket
  lift : mem (.localSlot 45) = .bits l.mode
  root : mem (.localSlot 46) = .pointer l.shift.context none

theorem picking (c : Cursor base l k ds mem)
    (tmp : mem (.localSlot 22) = .vector row)
    (ran : block h cleanup method (raw 33) mem s = some r) :
    r.pc = some 36 ∧ Picking base l k ds row r.heap ∧ r.heap (.localSlot 48) = .bits k ∧
      r.heap (.localSlot 49) = .bits l.ids.length := by
  let m := ((raw 33).body.foldlM step (saved mem l k ds)).getD mem
  have body : (raw 33).body.foldlM step mem = some m := by
    conv => lhs; rw [← c.saved_eq]
    rfl
  obtain ⟨cur,out,done,called,last⟩ := completed ran
  rw [body] at done
  cases done
  have eq : m = out := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  have term : (raw 33).exit = .check (.move (.slot 50 2098)) true
      (.bounds (.move (.slot 54 827)) (.copy (.slot 53 827))) 36 22 := rfl
  rw [term] at last
  obtain ⟨go,read⟩ := asserted last
  obtain ⟨v,_,_,took⟩ := HayateRustUllbcExit.bits read
  have heap : r.heap = replace m (.localSlot 50) .vacant :=
    (Prod.mk.inj (Option.some.inj took)).2.symm
  rw [heap]
  refine ⟨go,⟨c.keep_inputs _ ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl,tmp,rfl,rfl,rfl⟩,rfl,rfl⟩
  intro root
  refine Eq.trans ?_ (c.image root)
  cases root <;> rfl
def element := Place.index (.deref (.slot 5 43439) 30708) (.copy 48 827) 827

theorem query_step (ctx : Context base l mem) (pos : mem (.localSlot 48) = .bits k)
    (hit : l.ids[k]? = some index) :
    step mem (.assign (.slot 47 827) (.use (.copy element) true)) =
      some (replace mem (.localSlot 47) (.bits index)) := by
  have source : (Address.slice l.shift.queries l.ids.length).load mem =
      some (.array (l.ids.map Datum.bits)) := by
    change (address push (Address.slice l.queries l.ids.length)).load mem = _
    rw [ctx.image.load,ctx.valid.loaded]
    simp only [Option.map_some,value,map_eq,List.map_map]
    rfl
  have ptr : HayateRustUllbcHeap.address mem element =
      some (.element (.slice l.shift.queries l.ids.length) k) := by
    simp only [element,HayateRustUllbcHeap.address,HayateRustUllbcHeap.position,
      Address.load,ctx.queries,pos,Datum.present,Datum.target,Datum.bits?,Option.bind_eq_bind,
      Option.bind_some]
    rfl
  have read : HayateRustUllbcHeap.read mem element = some (.bits index) := by
    rw [HayateRustUllbcHeap.read,ptr,Option.bind_eq_bind,Option.bind_some,Address.load,source]
    simp only [Option.bind_eq_bind,Option.bind_some,Datum.elements,List.getElem?_map,hit,Option.map_some]
    rfl
  have arg : take mem (.copy element) = some (.bits index,mem) := by
    change (HayateRustUllbcHeap.read mem element).bind _ = _
    rw [read]
    rfl
  rw [step,assign,evaluate,arg]
  rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcLeafPick
