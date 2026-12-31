module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcMatrixExecution

@[expose] public section
/-!
# Derive successful matrix serialization from the actual Rust return
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcMatrixAvailable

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
open HayateRustUllbcParameterCalls (request response sites decl)
open HayateRustUllbcParameterSteps (Ran replied assigned_result dst next)
open HayateRustUllbcFixedVisible (Visible visible Encoded)
open HayateRustUllbcFixedFrame (Start Ready Captured ptr view zeros rootAt)
open HayateRustUllbcHashState (update_iff reset_iff effect_iff)
open HayateRustUllbcTableBorrows (reborrow)
variable {n₀ d₀ : Nat} {bytes words : Bytes}
open HayateRustUllbcMatrixFrame (method Frame Serializes tag pair Advanced afterMoves marked)

def Available (codec : Codec) (base : Heap) (a : Address) (buf : Buffers) :=
  ∀ {mem : Heap}, Visible base mem → mem (.localSlot 21) = tag → mem (.localSlot 5) = pair a →
    codec method mem (rootAt 5) = some buf

theorem written (same : Available codec base a buf)
    (vis : Visible base mem) (t : mem (.localSlot 21) = tag)
    (fields : mem (.localSlot 5) = pair a) (ptr₀ : mem (.localSlot 4) = ptr 5)
    (cfg : mem (.localSlot 10) = standard)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 4 mem s r) :
    ∃ msg, buf.vector = some msg := by
  let m := afterMoves 4 (edit mem [(4,ptr 5),(10,standard)])
  have moved : moves method 4 mem = some (request method 4 [ptr 5,standard],m) := by
    conv => lhs; rw [← overwrite cfg,← overwrite ptr₀]
    rfl
  have im : Visible base m := vis.change (by intro q; cases q <;> rfl)
  obtain ⟨ans,_,got,_⟩ := replied (by decide +kernel) ran moved
  change ((do let bs ← (← codec method m (rootAt 5)).vector
              pure (⟨owned bs,[]⟩ : Reply)) : Option Reply).map (fun x => (x,s)) =
    some (ans,r.state) at got
  simp only [same im t fields,Option.bind_eq_bind,Option.bind_some] at got
  cases out : buf.vector with
  | none => rw [out] at got; contradiction
  | some bs => exact ⟨bs,rfl⟩

theorem continued (loc : (method,j) ∈ sites)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method j mem s r) :
    r.pc = some (next method j) := by
  obtain ⟨_,_,_,_,go⟩ := completed ran
  rw [(HayateRustUllbcParameterSteps.shape loc).2.1,leave] at go
  exact (Prod.mk.inj (Option.some.inj go)).1.symm

/-- A returning run forces a completed vector encoding even when no
    global bound on the parameter sizes is available. -/
theorem available (same : Available codec base a buf)
    (start : Frame base a [] read (some j) mem) (early : j = 0 ∨ j = 2 ∨ j = 4)
    (ok : run (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup method gas (some j) mem s = some (post,s')) : ∃ msg, buf.vector = some msg := by
  induction gas generalizing j mem s with
  | zero => cases ok
  | succ gas ih =>
    rw [run] at ok
    obtain ⟨bb,hit,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨r,ran,tail⟩ := Option.bind_eq_some_iff.mp ok
    have block₀ : Ran codec full eval p orders read env cleanup fuel depth method j mem s r := by
      rw [Ran,raw,hit]
      exact ran
    rcases early with rfl | rfl | rfl
    · cases start with
      | start h =>
        have step₀ := (HayateRustUllbcMatrixInput.label (msg := []) h block₀).1
        have pc : r.pc = some 2 := continued (by decide +kernel) block₀
        rw [pc] at step₀ tail
        exact ih step₀ (.inr (.inl rfl)) tail
    · cases start with
      | label h t slice =>
        have step₀ := (HayateRustUllbcMatrixInput.config (msg := []) h t slice block₀).1
        have pc : r.pc = some 4 := continued (by decide +kernel) block₀
        rw [pc] at step₀ tail
        exact ih step₀ (.inr (.inr rfl)) tail
    · cases start with
      | input vis t fields ptr₀ cfg => exact written same vis t fields ptr₀ cfg block₀

theorem returned (safe : SafeDrop cleanup) (same : Available codec base a buf)
    (ok : run (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup method gas (some 0) (enter method base [.pointer a none]) s = some (post,s')) :
    ∃ msg, buf.vector = some msg ∧ post (.localSlot 0) = digest (read .shake msg) := by
  obtain ⟨msg,out⟩ := available same HayateRustUllbcMatrixExecution.initial (.inl rfl) ok
  refine ⟨msg,out,HayateRustUllbcMatrixExecution.returned safe ?_ ok⟩
  exact fun vis t fields => ⟨buf,same vis t fields,out⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcMatrixAvailable
