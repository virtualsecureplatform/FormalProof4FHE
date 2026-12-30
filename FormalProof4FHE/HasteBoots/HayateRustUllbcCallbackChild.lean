module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcCallbackOperands

@[expose] public section
/-!
# A successful callback returns the actual table-group reply
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcCallbackChild

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation Place Step Operand)
open HayateRustUllbcHeap (Datum Heap Address Root read)
open HayateRustUllbcStore (replace write)
open HayateRustUllbcRelocate (push value address)
open HayateRustUllbcMirror (mirror enter argument)
open HayateRustUllbcConditions (source source_mem)
open HayateRustUllbcDriver (Handler Receipt Next block invoke run call)
open HayateRustUllbcExit (Dispose)
open HayateRustUllbcCall (Request Reply prepare)
open HayateRustUllbcRvalue (step assign borrow)
open HayateRustUllbcMove (take)
open HayateRustUllbcStack (handler Frame Imports)
open HayateRustUllbcParallel (accepted)
open HayateRustUllbcTableBorrows (captures)
open HayateRustUllbcTableEnvironment (Bound args)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcPrivateImage (Words)
open HayateRustCalls (Call)
open HayateRustUllbcCallbackFrame
open HayateRustUllbcStackReturn (Returned at_site result)
open HayateRustUllbcExit (leave)
open HayateRustUllbcCallSites (primary)
open HayateRustReturnValues (target)
open HayateRustUllbcMirror (Mirror)
open HayateRustUllbcCallbackOperands (verify term prepared visible moved values)
open HayateRustUllbcWriteback (reply_iff paths Updates)
open HayateRustUllbcStore (root_eq)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {i j k n len x y u gas d fuel depth : Nat} {a b : Address}
    {mem host after post out init : Heap} {c : Call α} {xs : List Datum}
    {s t : S} {r : Next S} {ans : Reply} {lib : Imports S} {cleanup : Dispose}
    {req : Request} {inv : Invocation} {ev : Option Receipt}
variable {cur : Heap}
variable {h : Handler S} {changed last : Heap}
theorem finish (done : run h cleanup tableCallback.id gas (some 2) mem s = some (out,t)) :
    mem (.localSlot 0) = out (.localSlot 0) ∧ s = t := by
  obtain _|gas := gas
  · contradiction
  obtain ⟨bb,r,hit,move,rest⟩ := HayateRustUllbcDriver.split done
  cases positions.2.symm.trans hit
  obtain ⟨cur,after,body,called,exit⟩ := completed move
  change some (cur,s,(none : Option Receipt)) = some (after,r.state,r.receipt) at called
  change ((HayateRustUllbcExit.result false after).bind fun _ => some (none,after)) =
    some (r.pc,r.heap) at exit
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp exit
  obtain ⟨pc,heap⟩ := Prod.mk.inj (Option.some.inj eq)
  obtain ⟨val,st⟩ := Prod.mk.inj (Option.some.inj called)
  rw [← pc,← heap,← val,← (Prod.mk.inj st).1,run] at rest
  cases rest
  exact ⟨(HayateRustUllbcSeparate.preserved (d := 0) (by decide +kernel) body).symm,rfl⟩
theorem reply_unit (ran : Returned lib cleanup fuel depth tableWorker.id s after req verify
      out t ev d last changed ans)
    (unit : out (.localSlot 0) = accepted.value) : ans = accepted := by
  have zero : paths tableWorker.id = [] := by decide +kernel
  have writes := (reply_iff.mp ran.frame.returned).2
  rw [zero] at writes
  have none : ans.changes = [] :=
    (Option.some.inj (HayateRustUllbcWriteback.updates_iff.mpr writes)).symm
  have assigned := ran.assigned
  change some (replace changed (.localSlot 0) ans.value) = some out at assigned
  rw [← Option.some.inj assigned,root_eq] at unit
  cases ans
  simp only at unit none
  subst_vars
  rfl
theorem child
    (frame : Frame lib cleanup fuel depth tableCallback.id s host (args k) post accepted t) :
    ∃ after req d last cur, depth = d+1 ∧
      invokeBlock.body.foldlM step (enter tableCallback.id host (args k)) = some cur ∧
      prepare cur verify = some (req,after) ∧
      Frame lib cleanup fuel d tableWorker.id s after req.values last accepted t := by
  have done := frame.executed
  obtain _|fuel := fuel
  · contradiction
  obtain ⟨bb,r,entry,move,rest⟩ := HayateRustUllbcDriver.split done
  cases positions.1.symm.trans entry
  obtain ⟨cur,dest,body,called,exit⟩ := completed move
  rw [term,leave] at exit
  obtain ⟨pc,heap⟩ := Prod.mk.inj (Option.some.inj exit)
  rw [← pc,← heap] at rest
  obtain ⟨out,state⟩ := finish rest
  rw [term,call] at called
  have label : primary (siteHooks tableCallback.id invokeBlock.number) =
      some ⟨1,0,0⟩ := rfl
  have fn : target tableCallback.id ⟨1,0,0⟩ = .body tableWorker.id := rfl
  obtain ⟨req,after,d,last,changed,ans,moved,ran⟩ :=
    at_site (by decide +kernel) (source_mem positions.1) term label fn called
  have unit : dest (.localSlot 0) = accepted.value := out.trans (result frame)
  have eq := reply_unit ran unit
  subst ans
  exact ⟨after,req,d,last,cur,ran.lower,body,moved,state ▸ ran.frame⟩
/-- Entering tablePaths and its closure adds exactly two levels
    of address relocation. The group index is a separate word. -/
def forwarded (xs : List Datum) (k : Nat) :=
  (xs.map (value push)).map (value push) ++ [.bits k]

theorem forwarded_call (bound : Bound mem xs host)
    (arity : xs.length = (sourceBody tablePaths.id).arity)
    (word : Words tablePaths.id c xs)
    (frame : Frame lib cleanup fuel depth tableCallback.id s host (args k) post accepted t) :
    ∃ after d last, depth = d+1 ∧ Mirror host after ∧
      Frame lib cleanup fuel d tableWorker.id s after (forwarded xs k) last accepted t := by
  obtain ⟨a,b,len,x,y,eq,_,_,_,_,installed⟩ := fixed bound arity word
  obtain ⟨after,req,d,last,_,lower,body,sent,ran⟩ := child frame
  obtain ⟨same,kept⟩ := visible installed body sent
  rw [same] at ran
  rw [eq]
  exact ⟨after,d,last,lower,kept,ran⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcCallbackChild
