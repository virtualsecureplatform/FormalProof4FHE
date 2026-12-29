module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcFixedCalls

@[expose] public section
/-!
# Follow normal calls in hash_value_fixed.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcFixedSteps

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
open HayateRustUllbcFixedServices
open HayateRustUllbcFixedCalls (raw site calls request response answering)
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
variable {codec : Codec} {buf : Buffers} {len : Option Nat}
variable {used : Nat} {reply : Reply} {cap : Nat} {xs₀ : List Datum}
def next : Nat → Nat
  | 0 => 2 | 2 => 4 | 4 => 7 | 7 => 8 | 9 => 12 | 12 => 15
  | 13 => 16 | 16 => 18 | 18 => 21 | 19 => 22 | 21 => 24 | _ => 0

def dst : Nat → Nat
  | 0 => 3 | 2 => 5 | 4 => 4 | 7 => 6 | 9 => 18 | 12 => 14
  | 13 => 23 | 16 => 22 | 18 => 31 | 19 => 0 | 21 => 28 | _ => 0

def moves (i j : Nat) (mem : Heap) : Option (Request × Heap) := do
  let cur ← (raw i j).body.foldlM step mem
  prepare cur (site i j)

def Ran (codec : Codec) (eval : HayateRustUllbcTableServices.Eval)
    (p : Local) (orders : Order S) (read : Read) (env : Handler S) (cleanup : Dispose)
    (fuel depth i j : Nat) (mem : Heap) (s : S) (r : Next S) :=
  block (handler (libraryAt codec eval p orders read env) cleanup fuel depth)
    cleanup i (raw i j) mem s = some r
def cleanupAt : Nat → Nat
  | 0 => 1 | 9 | 12 => 11 | 18 | 21 => 20 | _ => 3

theorem shape (sel : Selected i) (loc : j ∈ calls) :
    (raw i j).number = j ∧
    (raw i j).exit = .call (site i j) (next j) (cleanupAt j) ∧
    (site i j).dest.direct = some (dst j) := by
  simp only [calls,List.mem_cons,List.not_mem_nil,or_false] at loc
  rcases loc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl,rfl⟩
/-- Reconstruct the response from the local implementation and
    retain the exact receipt for the corresponding monitored visit. -/
theorem called (sel : Selected i) (loc : j ∈ calls)
    (ran : Ran codec eval p orders read env cleanup fuel depth i j mem s r)
    (moved : moves i j mem = some (request i j vs,after)) :
    ∃ ans changed, response codec p read s i j after vs = some (ans,r.state) ∧
      effects after vs ans.changes = some changed ∧
      write changed (site i j).dest ans.value = some r.heap ∧
      r.pc = some (next j) ∧ r.receipt = some ⟨after,request i j vs,ans⟩ := by
  obtain ⟨num,term,_⟩ := shape sel loc
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  rw [moves,body,Option.bind_eq_bind,Option.bind_some] at moved
  rw [term,num,call,invoke,moved,Option.bind_eq_bind,Option.bind_some] at called
  simp only [answering (vs := vs) sel loc] at called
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
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcFixedSteps
