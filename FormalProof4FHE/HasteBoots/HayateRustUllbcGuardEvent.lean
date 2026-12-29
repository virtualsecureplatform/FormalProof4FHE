module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGuardLocal
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGuardCompare

@[expose] public section
/-!
# Derive the required raw value at every monitored poll, including comparisons
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGuardEvent

open HayateRustSource (sourceBody siteHooks releaseLayout count resultImplementation ResultOp)
open HayateRustUllbc (BasicBlock Invocation Target Operand)
open HayateRustUllbcCall (Function Request Reply prepare)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcTargets (implementation)
open HayateRustUllbcExit (checked success Dispose)
open HayateRustUllbcDriver (Handler Receipt invoke answer)
open HayateRustUllbcStack (Imports Child handler children)
open HayateRustUllbcResult
open HayateRustUllbcTargets (index)
open HayateRustUllbcInput (Input call)
open HayateRustUllbcProjection (regular)
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcResultSites
open HayateRustUllbcStore (write replace root_eq)
open HayateRustUllbcMove (takeAll take)
open HayateRustSource (returnNeeds ReturnNeed equivalentDecls)
open HayateRustUllbc (End Step Value Place)
open HayateRustUllbcRvalue (step assign evaluate ascribe)
open HayateRustUllbcProjection (Hook)
open HayateRustUllbcHeap (Root address operand read)
open HayateRustUllbcExit (leave choose drop readBits)
open HayateRustUllbcDriver (Next block)
open HayateRustUllbcGuards
open HayateRustUllbcProjection (callee)
open HayateRustMir (Instruction Poll SiteRef)
open HayateRustUllbcGuardBlocks
open HayateRustUllbcEffects (base store_away)
open HayateRustUllbcStore (store away)
open HayateRustUllbcHeap (Address)
open HayateRustUllbcSeparate
open HayateRustUllbcResultCall (assigned)
open HayateRustUllbcGuardMoves (followed observed wrote_error)
open HayateRustUllbcReplay (Good completed)
open HayateRustUllbcEffects (effects Change)
open HayateRustUllbcBranchReads (read_slot)
open HayateRustUllbcResultLaws (no_error)
open HayateRustUllbcConditions (source_mem source_number)
open HayateRustUllbcGuardTail (SafeDrop later accepted)
open HayateRustUllbcResultCall (executed first_arg)
open HayateRustUllbcResultLaws (expect reflected)
open HayateRustUllbcGuardCalls (success_before excludes)
open HayateRustUllbcGuardCheck (rule poll)
open HayateRustUllbcGuardBack (backward)
open HayateRustUllbcDriver (run)
open HayateRustUllbcStackReturn (Returned)
open HayateRustUllbcGuardRun (accepts poll_value accepts_iff)
open HayateRustUllbcPhases (Phase phases ending invocation instructions localStep count_eq)
open HayateRustUllbcProjection (statements)
open HayateRustUllbcSchedule (clear schedule)
open HayateRustUllbcBlock (tick)
open HayateRustUllbcEvent (Event)
open HayateRustUllbcOperands (Operands)
open HayateRustUllbcCallPosition (Head located)
open HayateRustUllbcCall (Service)
open HayateRustMir (Statement Callee)
open HayateRustUllbcGuardLocal (local_hook final_heap)
open HayateRustUllbcGuardCompare (comparison)
open HayateRustUllbcGuardBack (denied)
open HayateRustUllbcReceipt (atState)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k d n u : Nat} {bb : BasicBlock} {inv : Invocation}
    {req : Request} {mem after out : Heap} {s t : S} {ev : Option Receipt}
variable {op : ResultOp} {f : Payload} {lib : Imports S} {cleanup : Dispose}
    {fuel depth id : Nat}
variable {p : Place} {v : Datum} {test : Operand} {st : Step} {rhs : Value} {xs : List Step}
    {e : End} {pc : Option Nat} {result : Next S} {h : Handler S}
variable {how : Poll} {ref : SiteRef} {job : Option SiteRef} {b : Bool}
variable {addr : Address} {values : List Datum}
variable {before final : Heap} {gas : Nat}
variable {dst : Nat}
variable {ph : Phase} {service : Service} {oper : Operands}
    {post : Heap} {op₀ : Instruction} {ds : List Nat}
theorem compared
    (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (phase : (phases i bb)[k]? = some ph)
    (pos : (instructions i bb)[k]? = some (.invoke ref d .expectFalse none))
    (prior : ((phases i bb).take k).foldlM (tick service) before = some mem)
    (ticked : tick service mem ph = some post)
    (ran : block h cleanup i bb before s = some result)
    (next : later i result.pc result.heap)
    (active : ph.action = .localStep st) : post (.localSlot d) = .bits 0 := by
  obtain ⟨test,y,n,term,bad,flush,last,dst⟩ :=
    comparison top hit (local_hook phase pos active) pos
  have all := final_heap phase prior ticked term flush last
  obtain ⟨current,after,body,call,ok⟩ := completed ran
  cases Option.some.inj (all.symm.trans body)
  rw [term] at call ok
  have eq : post = after := (Prod.mk.inj (Option.some.inj call)).1
  rw [eq]
  rcases HayateRustUllbcExit.branch ok with ⟨read,_⟩|⟨_,yes⟩
  · exact read_slot dst read
  rw [yes] at next
  exact (denied bad next).elim
theorem invoked
    (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (phase : (phases i bb)[k]? = some ph)
    (pos : (instructions i bb)[k]? = some (.invoke ref d how job))
    (prior : ((phases i bb).take k).foldlM (tick (atState h i bb.number s)) before = some mem)
    (ticked : tick (atState h i bb.number s) mem ph = some post)
    (ran : block h cleanup i bb before s = some result)
    (next : later i result.pc result.heap)
    (active : ph.action = .invoke inv) : accepts how (post (.localSlot d)) := by
  have seen : Head ph (.invoke ref d how job) inv := .invoke active
  obtain ⟨_,_,j,u,term,first⟩ := located phase pos seen
  obtain ⟨_,need⟩ := poll top hit term first
  obtain ⟨z,w,eq,r,nxt⟩ := HayateRustUllbcCallPrefix.executed phase pos seen prior ran
  cases term.symm.trans eq
  rw [nxt,later,need,accepts_iff] at next
  obtain ⟨acc,run⟩ := HayateRustUllbcReceipt.invoked r
  obtain ⟨v,ok⟩ := run _ acc.matches
  rw [tick,active,HayateRustUllbcBlock.act,ok] at ticked
  cases ticked
  exact next
/-- Both comparison assignments and calls have the required Rust
    result in the post-instruction heap. -/
theorem poll_slot
    (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (phase : (phases i bb)[k]? = some ph)
    (pos : (instructions i bb)[k]? = some (.invoke ref d how job))
    (prior : ((phases i bb).take k).foldlM (tick (atState h i bb.number s)) before = some mem)
    (ticked : tick (atState h i bb.number s) mem ph = some post)
    (ran : block h cleanup i bb before s = some result)
    (next : later i result.pc result.heap)
    (event : Event (atState h i bb.number s) mem post ph (.invoke ref d how job) oper after) :
    accepts how (post (.localSlot d)) := by
  cases event with
  | call active => exact invoked top hit phase pos prior ticked ran next active
  | compare active => exact compared top hit phase pos prior ticked ran next active
theorem unwrap_slot
    (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (phase : (phases i bb)[k]? = some ph)
    (pos : (instructions i bb)[k]? = some (.unwrap d))
    (prior : ((phases i bb).take k).foldlM (tick service) before = some mem)
    (ran : block (handler (imports f lib) cleanup fuel depth) cleanup i bb before s = some result)
    (event : Event service mem post ph (.unwrap d) oper after) :
    success (post (.localSlot d)) = true ∧
      ∃ ty dst, post (.localSlot d) = .data ty (some 0) [result.heap (.localSlot dst)] := by
  cases event with
  | @unwrap inv _ _ _ _ active same =>
    have seen : Head ph (.unwrap d) inv := .unwrap active
    obtain ⟨_,_,j,u,term,first⟩ := located phase pos seen
    obtain ⟨z,w,eq,r,_⟩ := HayateRustUllbcCallPrefix.executed phase pos seen prior ran
    cases term.symm.trans eq
    obtain ⟨ty,ok,dst,_,payload⟩ :=
      HayateRustUllbcGuardCalls.unpacked top hit term r first
    rw [same]
    exact ⟨ok,ty,dst,payload⟩

theorem private_slot {k₀ : Nat} {ans : Reply}
    (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (phase : (phases i bb)[k]? = some ph)
    (pos : (instructions i bb)[k]? = some (.invoke ref d how job))
    (body : HayateRustReturnValues.target i ref = .body k₀)
    (term : bb.exit = .call inv j u) (next : later i (some j) post)
    (wrote : write after inv.dest ans.value = some post) :
    post (.localSlot d) = ans.value ∧ accepts how ans.value := by
  obtain ⟨_,seen⟩ := HayateRustUllbcPrivateEvent.head top hit phase pos rfl body
  obtain ⟨_,_,_,_,eq,first⟩ := located phase pos seen
  cases term.symm.trans eq
  obtain ⟨dst,guard⟩ := poll top hit term first
  have val := assigned dst wrote
  rw [later,guard,accepts_iff,val] at next
  exact ⟨val,next⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGuardEvent
