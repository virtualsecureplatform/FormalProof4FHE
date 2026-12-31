module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcParameterCalls

@[expose] public section
/-!
# Track the actual argument moves, replies, effects and control transfers
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcParameterSteps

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

open HayateRustUllbcFixedCalls (site raw)
open HayateRustUllbcFixedSteps (moves)
open HayateRustUllbcParameterServices (service libraryAt)
open HayateRustUllbcParameterCalls (sites request response answering)
open HayateRustUllbcFixedResponses (local_write)

def dst (i j : Nat) := (site i j).dest.direct.getD 0

def next (i j : Nat) :=
  match (raw i j).exit with
  | .call _ k _ => k
  | _ => 0

def cleanupAt (i j : Nat) :=
  match (raw i j).exit with
  | .call _ _ k => k
  | _ => 0

def Ran (codec full : Codec) (eval : HayateRustUllbcTableServices.Eval)
    (p : Local) (orders : Order S) (read : Read) (env : Handler S) (cleanup : Dispose)
    (fuel depth i j : Nat) (mem : Heap) (s : S) (r : Next S) :=
  block (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
    cleanup i (raw i j) mem s = some r

theorem shape (loc : (i,j) ∈ sites) :
    (raw i j).number = j ∧
    (raw i j).exit = .call (site i j) (next i j) (cleanupAt i j) ∧
    (site i j).dest.direct = some (dst i j) := by
  simp only [sites,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at loc
  rcases loc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨rfl,rfl,rfl⟩

/-- Reconstruct the response from the local implementation and
    retain the exact receipt for the corresponding monitored visit. -/
theorem called (loc : (i,j) ∈ sites)
    (ran : Ran codec full eval p orders read env cleanup fuel depth i j mem s r)
    (moved : moves i j mem = some (request i j vs,after)) :
    ∃ ans changed, response codec p read s i j after vs = some (ans,r.state) ∧
      effects after vs ans.changes = some changed ∧
      write changed (site i j).dest ans.value = some r.heap ∧
      r.pc = some (next i j) ∧ r.receipt = some ⟨after,request i j vs,ans⟩ := by
  obtain ⟨num,term,_⟩ := shape loc
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  rw [moves,body,Option.bind_eq_bind,Option.bind_some] at moved
  rw [term,num,call,invoke,moved,Option.bind_eq_bind,Option.bind_some] at called
  simp only [answering (vs := vs) loc] at called
  rw [term,leave] at go
  obtain ⟨pc,heap⟩ := Prod.mk.inj (Option.some.inj go)
  subst out
  cases got : response codec p read s i j after vs with
  | none => rw [got] at called; contradiction
  | some pair =>
    rcases pair with ⟨ans,t⟩
    rw [got] at called
    simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def] at called
    obtain ⟨v,read,called⟩ := Option.bind_eq_some_iff.mp called
    cases HayateRustUllbcBranchReads.present read
    obtain ⟨changed,done,called⟩ := Option.bind_eq_some_iff.mp called
    obtain ⟨result,wrote,eq⟩ := Option.bind_eq_some_iff.mp called
    have same := Prod.mk.inj (Option.some.inj eq)
    rw [same.1] at wrote
    exact ⟨_,_,by rw [← (Prod.mk.inj same.2).1],done,wrote,pc.symm,(Prod.mk.inj same.2).2.symm⟩

theorem replied (loc : (i,j) ∈ sites)
    (ran : Ran codec full eval p orders read env cleanup fuel depth i j mem s r)
    (moved : moves i j mem = some (request i j vs,after)) :
    ∃ ans changed, response codec p read s i j after vs = some (ans,r.state) ∧
      effects after vs ans.changes = some changed ∧
      r.heap = replace changed (.localSlot (dst i j)) ans.value ∧
      r.pc = some (next i j) ∧ r.receipt = some ⟨after,request i j vs,ans⟩ := by
  obtain ⟨reply,changed,got,eff,wrote,pos,event⟩ := called loc ran moved
  exact ⟨reply,changed,got,eff,local_write (shape loc).2.2 wrote,pos,event⟩

theorem assigned_result (loc : (i,j) ∈ sites)
    (ran : Ran codec full eval p orders read env cleanup fuel depth i j mem s r)
    (moved : moves i j mem = some (request i j vs,after))
    (handled : response codec p read s i j after vs = some (ans,s))
    (used : effects after vs ans.changes = some changed) :
    r.heap = replace changed (.localSlot (dst i j)) ans.value ∧
    r.pc = some (next i j) ∧ r.receipt = some ⟨after,request i j vs,ans⟩ := by
  obtain ⟨reply,post,got,eff,ok⟩ := replied loc ran moved
  rw [handled] at got
  cases (Prod.mk.inj (Option.some.inj got)).1
  cases Option.some.inj (used.symm.trans eff)
  exact ok


end
end FormalProof4FHE.HasteBoots.HayateRustUllbcParameterSteps
