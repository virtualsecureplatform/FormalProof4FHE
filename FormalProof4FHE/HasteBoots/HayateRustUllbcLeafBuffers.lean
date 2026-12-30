module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcLeafCounts

@[expose] public section
/-!
# Follow the capacity request and both vector allocations in table_hashes
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcLeafBuffers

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
theorem vector_read {op : VecOp} {dst ty : Nat}
    (quiet : HayateRustUllbcReadOnlyCalls.reads op = true) (hit : source method i = some bb)
    (term : bb.exit = .call inv j u)
    (target : HayateRustUllbcVectorSites.raw inv.func = some (d,op))
    (dest : inv.dest = .slot dst ty)
    (body : bb.body.foldlM step mem = some cur)
    (moved : prepare cur inv = some (req,after))
    (ran : Run eval p orders read env cleanup fuel depth bb mem s = some r) :
    r.pc = some j ∧ ∃ ans, HayateRustUllbcVectors.eval after op req.values = some ans ∧
      r.heap = replace after (.localSlot dst) ans.value ∧ r.receipt = some ⟨after,req,ans⟩ := by
  obtain ⟨_,out,done,called,last⟩ := completed ran
  rw [body] at done
  cases done
  rw [term,call] at called
  rw [term] at last
  obtain ⟨pc,held⟩ := Prod.mk.inj (Option.some.inj last)
  obtain ⟨_,_,ans,_,args,run,fx,wrote,_,receipt⟩ :=
    HayateRustUllbcVectors.executed top (source_mem hit) term target called
  cases Option.some.inj (moved.symm.trans args)
  rw [HayateRustUllbcReadOnlyCalls.vector quiet run] at fx
  cases fx
  rw [dest] at wrote
  cases wrote
  exact ⟨pc.symm,_,run,held.symm,receipt⟩

theorem capacity (ctx : Context base l mem) (flow : mem (.localSlot 8) = unitFlow)
    (ran : block h cleanup method (raw 7) mem s = some r) :
    r.pc = some 11 ∧ Context base l r.heap ∧
      r.heap (.localSlot 20) = .bits l.ids.length := by
  let start := replace mem (.localSlot 8) unitFlow
  let m := (((raw 7).body.take 7).foldlM step start).getD mem
  have arg := reborrow (mem := m) (dst := 21) (dest := 56194) (ty := 43439)
    (inner := 30708) (word := 827) (src := 5) ctx.queries
  have body : (raw 7).body.foldlM step mem =
      some (replace m (.localSlot 21) (.pointer l.shift.queries (some l.ids.length))) := by
    conv => lhs; rw [← overwrite flow]
    change (step m (.assign (.slot 21 56194) (.ref .shared (.deref (.slot 5 43439) 30708)
      (.copy (.metadata (.slot 5 43439) 827))))).bind _ = _
    rw [arg]
    rfl
  rw [block,body] at ran
  cases ran
  refine ⟨rfl,ctx.keep _ ?_ ctx.context ctx.columns ctx.heights ctx.mode
    ctx.queries ctx.width ctx.members,rfl⟩
  intro root
  refine Eq.trans ?_ (ctx.image root)
  cases root <;> rfl
def reserve : Invocation :=
  ⟨.slot 19 4687,.direct 702 "alloc::vec::impl::with_capacity",[.move (.slot 20 827)]⟩

theorem allocate (ctx : Context base l mem) (cap : mem (.localSlot 20) = .bits l.ids.length)
    (ran : Run eval p orders read env cleanup fuel depth (raw 11) mem s = some r) :
    r.pc = some 15 ∧ Context base l r.heap ∧ r.heap (.localSlot 19) = vector [] := by
  let current := edit mem [(20,.bits l.ids.length),(21,.vacant),(59,.bits 1)]
  let after := replace current (.localSlot 20) .vacant
  let req : Request := ⟨reserve,.direct 702,[.bits l.ids.length]⟩
  have body : (raw 11).body.foldlM step mem = some current := by
    conv => lhs; rw [← overwrite cap]
    rfl
  have term : (raw 11).exit = .call reserve 15 14 := rfl
  have args : prepare current reserve = some (req,after) := rfl
  obtain ⟨go,reply,op,eq,_⟩ := vector_read (i := 11) (op := .withCapacity) (d := 702)
    (dst := 19) (ty := 4687) rfl rfl term rfl rfl body args ran
  change HayateRustUllbcVectors.eval after .withCapacity [.bits l.ids.length] = some reply at op
  rw [HayateRustUllbcVectors.eval,ite_eq_left ctx.valid.small] at op
  cases op
  rw [eq]
  refine ⟨go,ctx.keep _ ?_ ctx.context ctx.columns ctx.heights ctx.mode
    ctx.queries ctx.width ctx.members,rfl⟩
  intro root
  refine Eq.trans ?_ (ctx.image root)
  cases root <;> rfl

theorem allocated (ctx : Context base l mem) (empty : mem (.localSlot 19) = vector [])
    (ran : Run eval p orders read env cleanup fuel depth (raw 15) mem s = some r) :
    r.pc = some 17 ∧ Context base l r.heap ∧ r.heap (.localSlot 19) = vector [] ∧
      r.heap (.localSlot 22) = .vector [] := by
  cases ran
  refine ⟨rfl,ctx.keep _ ?_ ctx.context ctx.columns ctx.heights ctx.mode
    ctx.queries ctx.width ctx.members,empty,rfl⟩
  intro root
  refine Eq.trans ?_ (ctx.image root)
  cases root <;> rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcLeafBuffers
