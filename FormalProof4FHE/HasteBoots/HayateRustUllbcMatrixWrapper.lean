module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcContextRoute

@[expose] public section
/-!
# A checked matrix context returns the digest through the Rust Result payload
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcMatrixWrapper

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation End Step Place Operand)
open HayateRustUllbcHeap (Heap Datum Address Root)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcDriver (Handler Receipt Next block invoke answer call run)
open HayateRustUllbcCall (Service Request Reply prepare)
open HayateRustUllbcExit (Dispose leave checked)
open HayateRustUllbcHashState (Bytes Output encode digest owner update Read)
open HayateRustUllbcHashCall (executed)
open HayateRustUllbcGuardTail (SafeDrop)
open HayateRustUllbcLocalLibrary (Local library local_call replay)
open HayateRustUllbcTableServices (helpers)
open HayateRustUllbcWorkerInputs (producing)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcStack (handler Imports)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcStore (write replace store load_store root_eq)
open HayateRustUllbcGroupFields (edit)
open HayateRustUllbcRvalue (step)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcResultCall (assigned)
open HayateRustUllbcRelocate (value address push map_eq)
open HayateRustUllbcMirror (enter Mirror mirror)
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcCallSites (primary)
open HayateRustUllbcFixedServices (Codec Buffers standard owned range writeBytes lengthResult)
open NativeTranscript (utf8)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k d n t u l fuel gas depth : Nat}
    {mem after post out base cur changed : Heap} {r : Next S} {s s' : S}
    {bb : BasicBlock} {inv : Invocation} {req : Request} {ans : Reply}
    {h env : Handler S} {read : Read} {p : Local} {orders : Order S} {cleanup : Dispose}
    {lib : Imports S} {eval : HayateRustUllbcTableServices.Eval}
    {ev : Option Receipt} {vs xs : List Datum} {v y : Datum} {a b : Address}
    {msg data : Bytes} {pc : Option Nat}
variable {codec full : Codec} {buf : Buffers} {len : Option Nat} {z : Output}

open HayateRustUllbcForwardFrames (raw)
open HayateRustUllbcFixedCalls (site)
open HayateRustUllbcForwardArguments (AtCall)
open HayateRustUllbcForwardChoice (proceed)
open HayateRustUllbcDigestReturns (relocated)
open HayateRustUllbcStack (Frame)
open HayateRustUllbcWriteback (reply reply_iff)
open HayateRustUllbcTargets (implementation)
open HayateRustUllbcPhases (Phase instructions phases)
open HayateRustMir (SiteRef Instruction Register Rhs)
open HayateRustReturnValues (target)
open HayateRustUllbcCapture (Segment capture captured collect)
open HayateRustUllbcBlock (beforeExit tick)
variable {svc : Service} {seg : Segment} {ph : Phase} {op : Instruction}
    {ref : SiteRef} {rhs : Rhs} {reg tags : Register} {last : Heap}

abbrev method := matrixContext.id
def wrapped (z : Output) := Datum.data 305 (some 0) [digest z]

theorem exported (slot : post (.localSlot 0) = wrapped z) :
    reply method mem vs post = some ⟨wrapped z,[]⟩ := by
  rw [reply_iff,slot]
  refine ⟨?_,.nil⟩
  change (wrapped z).present = some (value push (wrapped z))
  simp only [wrapped,value,map_eq,List.map_cons,List.map_nil,relocated]
  rfl

theorem blocks (hit : source method bb.number = some bb) :
    bb = raw method 0 ∨ bb = raw method 2 := by
  have seen := source_mem hit
  change bb ∈ [raw method 0,raw method 2] at seen
  simpa only [List.mem_cons,List.not_mem_nil,or_false] using seen

theorem operands
    (call₀ : AtCall method 0 (enter method base [.pointer a none]) req after) :
    req.values = [.pointer (address push a) none] ∧ Mirror base after := by
  have one : (enter method base [.pointer a none]) (.localSlot 1) =
      .pointer (address push a) none := by
    have arity : [Datum.pointer a none].length = (sourceBody method).arity := rfl
    exact HayateRustUllbcMirror.argument (k := 0) (v := .pointer a none) arity rfl
  obtain ⟨cur,inv,l,u,ran,e,packed⟩ := call₀
  rw [← overwrite one] at ran
  cases ran
  cases e
  cases packed
  refine ⟨rfl,?_⟩
  intro q
  refine Eq.trans ?_ (mirror method base [Datum.pointer a none] q)
  cases q <;> rfl

theorem finish (slot : mem (.localSlot 2) = digest z)
    (ran : block h cleanup method (raw method 2) mem s = some r) :
    r.pc = none ∧ r.heap (.localSlot 0) = wrapped z := by
  rw [← overwrite slot] at ran
  cases ran
  exact ⟨rfl,rfl⟩

theorem observed (slot : mem (.localSlot 2) = digest z)
    (reads : capture svc cleanup method (raw method 2) mem = some seg) :
    beforeExit method (raw method 2) seg.last (.localSlot 0) = wrapped z := by
  have seen := (captured reads).1
  rw [← overwrite slot] at seen
  have last := (Prod.mk.inj (Option.some.inj seen)).2
  rw [← last]
  rfl


theorem started (ran : block h cleanup method (raw method 0) mem s = some r) :
    r.pc = some 2 := by
  obtain ⟨_,_,_,_,go⟩ := completed ran
  exact (Prod.mk.inj (Option.some.inj go)).1.symm

theorem child (ran : block (handler lib cleanup fuel depth) cleanup method
    (raw method 0) mem s = some r) :
    ∃ req after d last ans, depth = d+1 ∧ AtCall method 0 mem req after ∧
      Frame lib cleanup fuel d matrixDigest.id s after req.values last ans r.state ∧
      r.heap (.localSlot 2) = ans.value := by
  let b := raw method 0
  obtain ⟨cur,out,body,called,exit⟩ := completed ran
  let inv := site method 0
  have term : b.exit = .call inv 2 1 := rfl
  change call _ _ _ _ _ b.exit = _ at called
  rw [term,call] at called
  have performed := called
  rw [invoke] at called
  obtain ⟨⟨req,m⟩,used,_⟩ := Option.bind_eq_some_iff.mp called
  have target₀ : implementation method b.number req.func = some matrixDigest.id := by
    obtain ⟨_,_,after,found,_⟩ := HayateRustUllbcCall.prepared used
    have eq : req.func = .direct 641 := (Prod.mk.inj (Option.some.inj found)).1.symm
    rw [eq]
    rfl
  have hit : b ∈ (sourceBody method).blocks := source_mem (j := 0) (i := method) (bb := b) rfl
  obtain ⟨d,last,changed,ans,ret⟩ := HayateRustUllbcStackReturn.performed
    (by decide +kernel) hit term used target₀ performed
  have heap := (Prod.mk.inj (Option.some.inj exit)).2
  refine ⟨req,m,d,last,ans,ret.lower,⟨cur,inv,2,1,body,term,used⟩,ret.frame,?_⟩
  rw [← heap]
  exact assigned (p := inv.dest) rfl ret.assigned


/-- Invert the two actual blocks. The child receives the same borrowed
    parameters and the parent wraps exactly the digest that it returned. -/
theorem route (ran : run (handler lib cleanup fuel depth) cleanup method gas
    (some 0) (enter method base [.pointer a none]) s = some (post,s')) :
    ∃ after d last t, depth = d+1 ∧ Mirror base after ∧
      run (handler lib cleanup fuel d) cleanup matrixDigest.id fuel (some 0)
        (enter matrixDigest.id after [.pointer (address push a) none]) s = some (last,t) ∧
      ∀ z, last (.localSlot 0) = digest z → post (.localSlot 0) = wrapped z := by
  obtain ⟨_,r,first,rest⟩ := proceed ran
  obtain ⟨req,after,d,last,ans,lower,called,frame,wrote⟩ := child first
  obtain ⟨values,im⟩ := operands called
  rw [started first] at rest
  obtain ⟨n,r₂,second,tail⟩ := proceed rest
  refine ⟨after,d,last,r.state,lower,im,values ▸ frame.executed,?_⟩
  intro z zero
  have sel : matrixDigest.id ∈ HayateRustUllbcDigestReturns.methods := by decide +kernel
  have eq := Option.some.inj (frame.returned.symm.trans
    (HayateRustUllbcDigestReturns.exported sel zero))
  rw [eq] at wrote
  obtain ⟨done,h⟩ := finish (z := z) wrote second
  rw [done,run] at tail
  cases tail
  exact h

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcMatrixWrapper
