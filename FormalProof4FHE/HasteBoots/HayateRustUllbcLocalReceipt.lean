module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGuardEvent

@[expose] public section
/-!
# Recover the actual moved request and private state transition from a receipt
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcLocalReceipt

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
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k u fuel depth : Nat} {bb : BasicBlock} {inv : Invocation}
    {mem after out : Heap} {s t : S} {ev : Option Receipt} {req : Request} {ans : Reply}
    {lib : Imports S} {cleanup : Dispose} {child : Child S} {ph : Payload}
    {h : Handler S} {step : Next S} {r : Receipt} {e : End} {ref : SiteRef}
theorem invoked (ran : invoke h i j s mem inv = some (out,t,some r)) :
    prepare mem inv = some (r.request,r.memory) ∧ h i j s r.memory r.request = some (r.reply,t) := by
  rw [invoke] at ran
  obtain ⟨⟨req,cur⟩,args,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨a,state,event⟩,got,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ran
  cases eq
  rw [answer] at got
  obtain ⟨kind,_,done⟩ := Option.bind_eq_some_iff.mp got
  cases kind with
  | external =>
    obtain ⟨⟨_,_⟩,run,eq⟩ := Option.bind_eq_some_iff.mp done
    cases eq
    exact ⟨args,run⟩
  | _ =>
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp done
    cases eq
theorem called (ran : HayateRustUllbcDriver.call h i j s mem e = some (out,t,some r)) :
    ∃ inv next unwind, e = .call inv next unwind ∧
      prepare mem inv = some (r.request,r.memory) ∧ h i j s r.memory r.request = some (r.reply,t) := by
  cases e <;> try cases ran
  case «call» inv next unwind =>
    obtain ⟨moved,used⟩ := invoked ran
    exact ⟨inv,next,unwind,rfl,moved,used⟩

theorem entered (ran : block h cleanup i bb mem s = some step) (seen : step.receipt = some r) :
    ∃ current inv j u, bb.exit = .call inv j u ∧
      prepare current inv = some (r.request,r.memory) ∧
      h i bb.number s r.memory r.request = some (r.reply,step.state) := by
  obtain ⟨current,_,_,used,_⟩ := completed ran
  rw [seen] at used
  exact ⟨current,called used⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcLocalReceipt
