module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcCallFamilies

@[expose] public section
/-!
# Locate each monitored call before the end of its block
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPending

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
/-- The designated call has yet to be reported by this sequence. -/
def Pending (i : Nat) (bb : BasicBlock) (k : Nat) (ref : SiteRef) :=
  ∃ j op, k ≤ j ∧ (instructions i bb)[j]? = some op ∧ name op = some ref
theorem real (hit : bb ∈ (sourceBody i).blocks)
    (onSite : primary (siteHooks i bb.number) = some ref) :
    ∃ inv j u, bb.exit = .call inv j u ∧ inv.dest.direct.isSome = true := by
  have ok := HayateRustUllbcAlignment.monitoring hit
  cases hook : siteHooks i bb.number <;> rw [hook] at onSite ok <;> try contradiction
  all_goals
    cases term : bb.exit <;> simp only [hookOK,term,resultSite,Bool.and_eq_true] at ok <;>
      try contradiction
    refine ⟨_,_,_,rfl,?_⟩
    first | exact ok.2 | exact ok.1.2 | exact ok.2.1

theorem scheduled (onSite : primary label = some ref)
    (slot : inv.dest.direct.isSome = true) :
    ∃ op, ((callee releaseLayout label inv).interpret d)[0]? = some op ∧
      name op = some ref := by
  obtain ⟨k,eq⟩ := Option.isSome_iff_exists.mp slot
  unfold callee
  rw [eq]
  cases label <;> cases onSite
  all_goals first | exact ⟨_,rfl,rfl⟩ | dsimp only; split <;> exact ⟨_,rfl,rfl⟩
theorem start (hit : bb ∈ (sourceBody i).blocks)
    (onSite : primary (siteHooks i bb.number) = some ref) :
    Pending i bb 0 ref := by
  obtain ⟨inv,j,u,term,dst⟩ := real hit onSite
  obtain ⟨op,pos,eq⟩ := scheduled (d := inv.dest.base.getD 0) onSite dst
  let first := (statements releaseLayout (siteHooks i bb.number) bb.body).map Statement.interpret
  refine ⟨first.length,op,by omega,?_,eq⟩
  rw [instructions,term]
  rw [List.getElem?_append_right (Nat.le_refl first.length),Nat.sub_self]
  exact pos

theorem advance (pos : (instructions i bb)[k]? = some op) (off : name op = none)
    (todo : Pending i bb k ref) : Pending i bb (k+1) ref := by
  obtain ⟨j,o,lt,hit,yes⟩ := todo
  by_cases e : k = j
  · subst k
    cases pos.symm.trans hit
    rw [off] at yes
    contradiction
  exact ⟨j,o,by omega,hit,yes⟩

theorem done (todo : Pending i bb (instructions i bb).length ref) : False := by
  obtain ⟨j,o,le,hit,_⟩ := todo
  rw [List.getElem?_eq_none le] at hit
  contradiction
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPending
