module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcReplay

@[expose] public section
/-!
# Recover ordinary Rust calls and error propagation for a fixed service
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPassive

open HayateRustUllbc (BasicBlock Invocation End)
open HayateRustUllbcHeap (Heap Datum)
open HayateRustUllbcCall (Service Request Reply prepare respond compute)
open HayateRustUllbcStore (write)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcExit (Dispose leave checked success)
open HayateRustUllbcConditions (source)
open HayateRustUllbcDriver
open HayateRustUllbcReceipt (atState Account called)
open HayateRustUllbcCapture (Segment capture)
open HayateRustUllbcReplay (Good inherited replay)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {mem out : Heap} {s t : S} {lib : Service} {cleanup : Dispose}
    {i j k fuel gas : Nat} {pc : Option Nat} {inv : Invocation} {bb : BasicBlock}
    {req : Request} {reply : Reply}
    {h : Handler S} {ev : Option Receipt} {term : End} {res : Next S}
def passive (lib : Service) : Handler Unit :=
  fun _ _ _ mem req => (lib mem req).map fun reply => (reply,())

theorem frozen {res : Next Unit} (ok : block (passive lib) cleanup i bb mem () = some res) :
    Matches lib res.receipt := by
  have account := HayateRustUllbcReplay.charged ok
  intro r eq
  rw [eq,Account,passive] at account
  obtain ⟨z,run,rest⟩ := Option.map_eq_some_iff.mp account
  cases rest
  exact run
theorem answer_of (ok : respond lib mem req = some reply) (i j : Nat) :
    ∃ ev, answer (passive lib) i j () mem req = some (reply,(),ev) := by
  rw [respond] at ok
  obtain ⟨op,kind,run⟩ := Option.bind_eq_some_iff.mp ok
  cases op with
  | external inv =>
    change lib mem req = some reply at run
    refine ⟨some ⟨mem,req,reply⟩,?_⟩
    simp only [answer,kind,passive,run,Option.bind_eq_bind,Option.bind_some,Option.map_some,pure]
  | _ =>
    obtain ⟨n,got,rfl⟩ := Option.map_eq_some_iff.mp run
    refine ⟨none,?_⟩
    simp only [answer,kind,got,Option.bind_eq_bind,Option.bind_some,pure]

theorem call_of (ok : HayateRustUllbcBlock.call lib mem term = some out) (i j : Nat) :
    ∃ ev, call (passive lib) i j () mem term = some (out,(),ev) := by
  cases term with
  | call inv next unwind =>
    rw [HayateRustUllbcBlock.call] at ok
    obtain ⟨⟨v,after⟩,used,eq⟩ := Option.map_eq_some_iff.mp ok
    subst out
    obtain ⟨rq,before,r,changed,args,got,valid,done,stored⟩ :=
      HayateRustUllbcCall.invoked used
    obtain ⟨ev,replied⟩ := answer_of got i j
    exact ⟨ev,by simp only [call,invoke,args,replied,valid,done,stored,
      Option.bind_eq_bind,Option.bind_some,pure]⟩
  | _ => cases ok; exact ⟨none,rfl⟩
theorem leave_of (ok : leave cleanup (checked i) mem term = some (pc,out)) :
    leave cleanup false mem term = some (pc,out) ∧ Good i pc out := by
  cases term with
  | ret =>
    cases h : checked i with
    | false =>
      rw [h] at ok
      exact ⟨ok,fun _ q => by rw [h] at q; contradiction⟩
    | true =>
      rw [h] at ok
      obtain ⟨rfl,rfl,v,read,succ⟩ := HayateRustUllbcExit.checked_return ok
      refine ⟨?_,?_⟩
      · rw [leave,HayateRustUllbcExit.result,read]; rfl
      · intro _ _
        cases h₀ : out (.localSlot 0) <;> rw [h₀] at read <;> cases read <;> exact succ
  | abort => cases ok
  | jump | call => cases ok; exact ⟨rfl,fun h => by cases h⟩
  | drop =>
    refine ⟨ok,?_⟩
    rw [leave] at ok
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact fun h => by cases h
  | check | bool | switchInt =>
    refine ⟨ok,?_⟩
    rw [leave] at ok
    obtain ⟨⟨_,_⟩,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    simp only at eq
    try split at eq
    all_goals cases eq <;> exact fun h => by cases h
theorem block_of (ok : HayateRustUllbcBlock.run lib cleanup i bb mem = some (pc,out)) :
    ∃ ev, block (passive lib) cleanup i bb mem () = some ⟨pc,out,(),ev⟩ ∧ Good i pc out := by
  rw [HayateRustUllbcBlock.run] at ok
  obtain ⟨_,body,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,used,end₀⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨ev,done⟩ := call_of used i bb.number
  obtain ⟨leave,good⟩ := leave_of end₀
  exact ⟨ev,by simp only [block,body,done,leave,Option.bind_eq_bind,Option.bind_some,pure],good⟩
theorem checked_run
    (ok : run (passive lib) cleanup i fuel pc mem () = some (out,()))
    (good : Good i none out) :
    HayateRustUllbcExecute.run lib cleanup i fuel pc mem = some out := by
  induction fuel generalizing pc mem with
  | zero => cases pc <;> cases ok; rfl
  | succ fuel ih =>
    cases pc with
    | none => cases ok; rfl
    | some j =>
      obtain ⟨bb,next,hit,step,tail⟩ := HayateRustUllbcDriver.split ok
      have ran := replay step (inherited tail good) (frozen step)
      simp only [HayateRustUllbcExecute.run,hit,ran,Option.bind_eq_bind,Option.bind_some]
      exact ih tail

theorem unchecked_run
    (ok : HayateRustUllbcExecute.run lib cleanup i fuel (some j) mem = some out) :
    run (passive lib) cleanup i fuel (some j) mem () = some (out,()) ∧ Good i none out := by
  induction fuel generalizing j mem with
  | zero => cases ok
  | succ fuel ih =>
    obtain ⟨bb,next,after,hit,step,tail⟩ := HayateRustUllbcExecute.split ok
    obtain ⟨ev,ret,good⟩ := block_of step
    simp only [run,hit,ret,Option.bind_eq_bind,Option.bind_some]
    cases next with
    | none =>
      rw [HayateRustUllbcExecute.run] at tail
      cases tail
      rw [run]
      exact ⟨rfl,good⟩
    | some k => exact ih tail

theorem equivalent :
    HayateRustUllbcExecute.run lib cleanup i fuel (some j) mem = some out ↔
      run (passive lib) cleanup i fuel (some j) mem () = some (out,()) ∧ Good i none out :=
  ⟨unchecked_run,fun h => checked_run h.1 h.2⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPassive
