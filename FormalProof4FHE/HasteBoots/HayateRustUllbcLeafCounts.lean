module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcLeafStart

@[expose] public section
/-!
# Derive the successful count check from the constructor reached by table_hashes
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcLeafCounts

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
/-- Recover a direct helper call and its return slot without an
    assumed association between an evaluation and a receipt. -/
theorem returned {op : HayateRustUllbcTableServices.Op} {dst ty : Nat}
    (quiet : Quiet eval) (hit : source method i = some bb)
    (term : bb.exit = .call inv j u)
    (target : HayateRustUllbcTableServices.raw inv.func = some (d,op))
    (dest : inv.dest = .slot dst ty)
    (body : bb.body.foldlM step mem = some cur)
    (moved : prepare cur inv = some (req,after))
    (ran : Run eval p orders read env cleanup fuel depth bb mem s = some r) :
    r.pc = some j ∧ ∃ ans, eval after op req.values = some ans ∧
      r.heap = replace after (.localSlot dst) ans.value ∧ r.receipt = some ⟨after,req,ans⟩ := by
  obtain ⟨_,out,done,called,last⟩ := completed ran
  rw [body] at done
  cases done
  rw [term,call] at called
  rw [term] at last
  obtain ⟨pc,held⟩ := Prod.mk.inj (Option.some.inj last)
  obtain ⟨_,_,ans,_,args,run,fx,wrote,_,receipt⟩ :=
    HayateRustUllbcTableServices.executed top (source_mem hit) term target called
  cases Option.some.inj (moved.symm.trans args)
  rw [quiet run] at fx
  cases fx
  rw [dest] at wrote
  cases wrote
  exact ⟨pc.symm,_,run,held.symm,receipt⟩

theorem count_result (ops : Operations eval) (ctx : Context base l mem)
    (ran : Run eval p orders read env cleanup fuel depth (raw 2) (ready mem l) s = some r)
    (next : r.pc = some 4 → success (r.heap (.localSlot 9)) = true) :
    r.pc = some 4 ∧ l.Counted eval base ∧ Context base l r.heap ∧
      r.heap (.localSlot 9) = checked.value := by
  have term : (raw 2).exit = .call countCall 4 3 := rfl
  obtain ⟨go,reply,run,heap,_⟩ := returned (i := 2) (d := 3338) (op := .countCheck)
    (dst := 9) (ty := 8008) ops.quiet rfl term rfl rfl rfl (operands mem l) ran
  have good := next go
  rw [heap,root_eq] at good
  cases ops.check run good
  have im : Mirror base (afterCount mem l) := by
    intro root
    refine Eq.trans ?_ (ctx.image root)
    cases root <;> rfl
  rw [heap]
  exact ⟨go,⟨_,im,run⟩,ctx.keep _ (HayateRustUllbcGroupLayout.Layout.updated im _ _)
    rfl rfl rfl rfl rfl rfl rfl,rfl⟩
def unitFlow := Datum.data 832 (some 0) [.tuple []]

theorem branch (ctx : Context base l mem) (ok : mem (.localSlot 9) = checked.value)
    (ran : Run eval p orders read env cleanup fuel depth (raw 4) mem s = some r) :
    r.pc = some 6 ∧ Context base l r.heap ∧ r.heap (.localSlot 8) = unitFlow := by
  rw [← overwrite ok] at ran
  cases ran
  refine ⟨rfl,ctx.keep _ ?_ ctx.context ctx.columns ctx.heights ctx.mode
    ctx.queries ctx.width ctx.members,rfl⟩
  intro root
  refine Eq.trans ?_ (ctx.image root)
  cases root <;> rfl

theorem switch (ctx : Context base l mem) (ok : mem (.localSlot 8) = unitFlow)
    (ran : block h cleanup method (raw 6) mem s = some r) :
    r.pc = some 7 ∧ Context base l r.heap ∧ r.heap (.localSlot 8) = unitFlow := by
  rw [← overwrite ok] at ran
  cases ran
  refine ⟨rfl,ctx.keep _ ?_ ctx.context ctx.columns ctx.heights ctx.mode
    ctx.queries ctx.width ctx.members,rfl⟩
  intro root
  refine Eq.trans ?_ (ctx.image root)
  cases root <;> rfl
/-- Use the actual ControlFlow consumer to reflect its successful
    continuation back to the preceding Result, even when there is no
    guard annotation on the helper's own return edge. -/
theorem succeeds (hit : source method i = some (raw i))
    (plan : HayateRustUllbcGuardBlocks.pass method d (raw i) = true)
    (ran : Run eval p orders read env cleanup fuel depth (raw i) mem s = some r)
    (next : later method r.pc r.heap) : success (mem (.localSlot d)) = true := by
  obtain ⟨_,_,body,called,last⟩ := completed ran
  exact HayateRustUllbcGuardBack.passing (fuel := fuel) (depth := depth)
    (f := (helpers eval p).payload)
    (lib := restrict (producing (helpers eval p))
      (scheduled orders (HayateRustUllbcDigestSites.separate (service read) env)))
    plan top (source_mem hit) body called last next

theorem count_pass : HayateRustUllbcGuardBlocks.pass method 9 (raw 4) = true := by decide +kernel

theorem join_pass : HayateRustUllbcGuardBlocks.pass method 30 (raw 28) = true := by decide +kernel
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcLeafCounts
