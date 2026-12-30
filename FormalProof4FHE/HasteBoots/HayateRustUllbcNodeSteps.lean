module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcNodeServices

@[expose] public section
/-!
# Recover all eight calls inside a release Merkle node
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcNodeSteps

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
open HayateRustUllbcFixedServices (Codec)
open HayateRustUllbcFixedCalls (raw site)
open HayateRustUllbcDigestAdapters (view equal field)
open HayateRustUllbcHashState (history_iff message_iff update_iff reset_iff effect_iff)
open TranscriptFrame (littleEndian)
open HayateRustUllbcNodeServices (method libraryAt decl response request calls answering)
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
variable {codec : Codec} {len : Option Nat}
variable {used : Nat} {reply : Reply} {cap : Nat} {xs₀ : List Datum}
variable {x₀ x₁ : Output} {lv : Fin 256} {ix : Fin (2^32)}
def next : Nat → Nat
  | 0 => 2 | 2 => 4 | j => j+1

def dst : Nat → Nat
  | 0 => 5 | 2 => 6 | 10 => 8 | 11 => 30 | 12 => 27 | 13 => 35 | 14 => 32 | _ => 0

def moves (j : Nat) (mem : Heap) : Option (Request × Heap) := do
  let cur ← (raw method j).body.foldlM step mem
  prepare cur (site method j)

def Ran (codec : Codec) (eval : HayateRustUllbcTableServices.Eval)
    (p : Local) (orders : Order S) (read : Read) (env : Handler S) (cleanup : Dispose)
    (fuel depth j : Nat) (mem : Heap) (s : S) (r : Next S) :=
  block (handler (libraryAt codec eval p orders read env) cleanup fuel depth)
    cleanup method (raw method j) mem s = some r

def unwind : Nat → Nat
  | 0 => 1
  | _ => 3

theorem shape (loc : j ∈ calls) :
    (raw method j).number = j ∧
    (raw method j).exit = .call (site method j) (next j) (unwind j) ∧
    (site method j).dest.direct = some (dst j) := by
  simp only [calls,List.mem_cons,List.not_mem_nil,or_false] at loc
  rcases loc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl,rfl⟩
/-- Reconstruct the response from the local implementation and
    retain the exact receipt for the corresponding monitored visit. -/
theorem called (loc : j ∈ calls)
    (ran : Ran codec eval p orders read env cleanup fuel depth j mem s r)
    (moved : moves j mem = some (request j vs,after)) :
    ∃ ans changed, response read j after vs = some ans ∧
      effects after vs ans.changes = some changed ∧
      write changed (site method j).dest ans.value = some r.heap ∧
      r.pc = some (next j) ∧ r.receipt = some ⟨after,request j vs,ans⟩ := by
  obtain ⟨num,term,_⟩ := shape loc
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  rw [moves,body,Option.bind_eq_bind,Option.bind_some] at moved
  rw [term,num,call,invoke,moved,Option.bind_eq_bind,Option.bind_some] at called
  simp only [answering (vs := vs) loc] at called
  rw [term,leave] at go
  obtain ⟨pc,heap⟩ := Prod.mk.inj (Option.some.inj go)
  subst out
  cases got : response read j after vs with
  | none => rw [got] at called; contradiction
  | some ans =>
    rw [got] at called
    simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,Option.pure_def] at called
    obtain ⟨v,read,called⟩ := Option.bind_eq_some_iff.mp called
    cases HayateRustUllbcBranchReads.present read
    obtain ⟨changed,done,called⟩ := Option.bind_eq_some_iff.mp called
    obtain ⟨result,wrote,eq⟩ := Option.bind_eq_some_iff.mp called
    have same := Prod.mk.inj (Option.some.inj eq)
    rw [same.1] at wrote
    exact ⟨_,_,rfl,done,wrote,pc.symm,(Prod.mk.inj same.2).2.symm⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcNodeSteps
