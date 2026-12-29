module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPending

@[expose] public section
/-!
# Recover the receipt from the local conversion of an observed reply
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcReport

open HayateRustSource (sourceBody siteHooks count ResultOp resultImplementation)
open HayateRustUllbc (BasicBlock Invocation Target End)
open HayateRustUllbcCall (Request Reply Service prepare)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcDriver (Handler Receipt Matches invoke answer Next block)
open HayateRustUllbcExit (Dispose)
open HayateRustUllbcStack (Child Imports handler children)
open HayateRustUllbcCallSites (primary)
open HayateRustUllbcTargets (implementation)
open HayateRustUllbcResult (Payload imports eval)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcReceipt (Account)
open HayateRustMir (SiteRef)
open HayateRustUllbcLocalReceipt (entered)
open HayateRustUllbcLocalLibrary
open HayateRustUllbcCallSites (body)
open HayateRustUllbcResultSites (fn)
open HayateRustUllbcInput (call)
open HayateRustSource (releaseLayout)
open HayateRustUllbcProjection (Hook callee terminator statements)
open HayateRustUllbcPhases (instructions)
open HayateRustUllbcCallPrefix (name)
open HayateRustUllbcValidation (hookOK resultSite)
open HayateRustMir (Statement Instruction)
open HayateRustWordFlow (calls)
open HayateRustUllbcPhases (Phase ending phases localStep)
open HayateRustUllbcCallPosition (Head located)
open HayateRustUllbcPrivateSites (local_name terminal)
open HayateRustUllbcPrivateEvent (request)
open HayateRustUllbcBlock (tick)
open HayateRustUllbcEvent (Event)
open HayateRustUllbcOperands (Operands)
open HayateRustUllbcSchedule (schedule clear)
open HayateRustUllbcReceipt (atState)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k u fuel depth : Nat} {bb : BasicBlock} {inv : Invocation}
    {mem after out : Heap} {s t : S} {ev : Option Receipt} {req : Request} {ans : Reply}
    {lib : Imports S} {cleanup : Dispose} {child : Child S} {ph : Payload}
    {h : Handler S} {step : Next S} {r : Receipt} {e : End} {ref : SiteRef}
variable {label : Hook} {n d : Nat} {op : Instruction}
variable {q : Phase} {read showReply : Service} {oper : Operands} {before post : Heap}
/-- A local conversion rule for the actual input to an observed
    function. It does not receive the block's receipt or final state. -/
def Reports (actual visible : Service) (args : Operands) (mem : Heap) : Prop :=
  ∀ ⦃req : Request⦄, args = .call req → ∀ ⦃ans⦄, actual mem req = some ans →
    visible mem req = some ans
theorem head (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u)
    (phase : (phases i bb)[k]? = some q)
    (pos : (instructions i bb)[k]? = some op)
    (label : name op = some ref) : Head q op inv := by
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
    have tag := local_name _ (List.mem_of_getElem? pos) label
    have audit := HayateRustUllbcAlignment.monitoring hit
    simp only [hookOK,tag,term] at audit
    contradiction
  rw [List.getElem?_append_right ge,eq] at pos
  rw [List.getElem?_append_right (show gs.length ≤ k by omega)] at phase
  rw [term] at pos
  simp only [ending,term] at phase
  exact terminal phase pos label
theorem matched (hit : bb ∈ (sourceBody i).blocks)
    (phase : (phases i bb)[k]? = some q)
    (pos : (instructions i bb)[k]? = some op)
    (label : name op = some ref)
    (prior : ((phases i bb).take k).foldlM (tick read) before = some mem)
    (ran : block h cleanup i bb before s = some step)
    (event : Event read mem post q op oper after)
    (ok : Reports (atState h i bb.number s) showReply oper after) :
    Matches showReply step.receipt := by
  intro r seen
  obtain ⟨cur,_,body,call,_⟩ := completed ran
  rw [seen] at call
  obtain ⟨inv,j,u,term,took,done⟩ := HayateRustUllbcLocalReceipt.called call
  have first := head hit term phase pos label
  obtain ⟨req,eq,moved⟩ := request first event
  have same := Option.some.inj
    (body.symm.trans (HayateRustUllbcCallPrefix.before_call phase pos first prior))
  rw [same] at took
  cases Option.some.inj (took.symm.trans moved)
  exact ok eq (by rw [atState,done]; rfl)
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcReport
