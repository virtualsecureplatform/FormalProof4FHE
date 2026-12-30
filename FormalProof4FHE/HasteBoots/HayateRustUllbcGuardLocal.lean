module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGuardRun

@[expose] public section
/-!
# Locate a local comparison and its post-assignment heap in the raw execution
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGuardLocal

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
theorem terminal (endPos : ph ∈ ending i bb ds)
    (active : ph.action = .localStep st) : False := by
  unfold ending at endPos
  dsimp only at endPos
  cases e : bb.exit <;> rw [e] at endPos <;> try contradiction
  case ret =>
    cases hook : siteHooks i bb.number <;> rw [hook] at endPos <;> try contradiction
    cases List.mem_singleton.mp endPos
    contradiction
  case call inv _ _ =>
    change ph ∈ invocation _ inv _ at endPos
    generalize callee releaseLayout (siteHooks i bb.number) inv = x at endPos
    cases x <;> simp only [invocation,List.mem_cons,List.not_mem_nil,or_false] at endPos
    all_goals first
      | subst ph; contradiction
      | rcases endPos with rfl|rfl <;> contradiction
theorem local_hook (phase : (phases i bb)[k]? = some ph)
    (pos : (instructions i bb)[k]? = some (.invoke ref d how job))
    (active : ph.action = .localStep st) : siteHooks i bb.number = .comparison ref := by
  let gs := (schedule bb.body).groups.map localStep
  let sts := (statements releaseLayout (siteHooks i bb.number) bb.body).map Statement.interpret
  have eq : sts.length = gs.length := by
    have h := congrArg List.length
      (HayateRustUllbcOperations.slots releaseLayout (siteHooks i bb.number) bb.body)
    rw [List.length_map,List.length_map] at h
    simp only [sts,gs,List.length_map,HayateRustUllbcSchedule.length]
    exact h
  simp only [phases] at phase
  simp only [instructions] at pos
  rcases Nat.lt_or_ge k sts.length with lt | ge
  · rw [List.getElem?_append_left lt] at pos
    exact HayateRustUllbcPrivateSites.local_name _ (List.mem_of_getElem? pos) rfl
  rw [List.getElem?_append_right (show gs.length ≤ k by omega)] at phase
  exact (terminal (List.mem_of_getElem? phase) active).elim
theorem whole (phase : (phases i bb)[k]? = some ph)
    (prior : ((phases i bb).take k).foldlM (tick service) before = some mem)
    (ticked : tick service mem ph = some post)
    (last : k+1 = (phases i bb).length) :
    (phases i bb).foldlM (tick service) before = some post := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp phase
  have all := List.take_succ_eq_append_getElem lt
  rw [last,List.take_length,eq] at all
  rw [all,List.foldlM_append,prior]
  simp only [Option.bind_eq_bind,Option.bind_some,List.foldlM_cons,ticked,List.foldlM_nil,pure]

theorem final_heap (phase : (phases i bb)[k]? = some ph)
    (prior : ((phases i bb).take k).foldlM (tick service) before = some mem)
    (ticked : tick service mem ph = some post)
    (term : bb.exit = .bool test j u)
    (flush : (schedule bb.body).finalDead = [])
    (last : k+1 = (phases i bb).length) :
    bb.body.foldlM step before = some post := by
  have all := whole phase prior ticked last
  simp only [phases,ending,term,List.append_nil,HayateRustUllbcBlock.locals] at all
  rw [← HayateRustUllbcSchedule.complete,HayateRustUllbcSchedule.run,all,flush]
  rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGuardLocal
