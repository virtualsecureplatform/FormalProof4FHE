module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPlainDestructors

@[expose] public section
/-!
# Retry the same input on a fresh vector and obtain the full slice
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPlainVector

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
open HayateRustUllbcPlainFrame (method Frame Advanced Written Retry afterMoves marked)

theorem retry (h : Retry base a mem) (error : buf.stack = some (none,data))
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 12 mem s r) :
    Advanced base a buf read 12 r := by
  let m := afterMoves 12 (replace mem (.localSlot 1) (.pointer (address push a) none))
  have moved : moves method 12 mem = some (request method 12 [],m) := by
    conv => lhs; rw [← overwrite h.one]
    rfl
  have ok : response codec p read s method 12 m [] = some (⟨standard,[]⟩,s) := rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved ok (changed := m) rfl
  refine ⟨?_,trivial⟩
  rw [pos,heap]
  refine Frame.again ⟨⟨h.vis.change ?_,rfl⟩,h.three⟩ error rfl rfl
  intro q
  cases q <;> rfl

theorem vector (same : Encoded codec method base a buf)
    (h : Retry base a mem) (error : buf.stack = some (none,data))
    (input : mem (.localSlot 22) = .pointer (address push a) none)
    (config : mem (.localSlot 23) = standard)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 15 mem s r) :
    Advanced base a buf read 15 r := by
  let m := afterMoves 15 (edit mem [(22,.pointer (address push a) none),(23,standard)])
  let vs := [Datum.pointer (address push a) none,standard]
  have moved : moves method 15 mem = some (request method 15 vs,m) := by
    conv => lhs; rw [← overwrite config,← overwrite input]
    rfl
  have vis : Visible base m := by
    apply h.vis.change
    intro q
    cases q <;> rfl
  obtain ⟨ans,changed,got,eff,heap,pos,_⟩ := replied (by decide +kernel) ran moved
  change ((do let msg ← (← codec method m (address push a)).vector
              pure (⟨owned msg,[]⟩ : Reply)) : Option Reply).map (fun x => (x,s)) =
    some (ans,r.state) at got
  simp only [same vis,Option.bind_eq_bind,Option.bind_some] at got
  cases out : buf.vector with
  | none => rw [out] at got; contradiction
  | some msg =>
    rw [out,Option.bind_some] at got
    cases (Prod.mk.inj (Option.some.inj got)).1
    cases eff
    refine ⟨?_,trivial⟩
    rw [pos,heap]
    exact Frame.unwrap (Captured.vector error out) h.three rfl

def message := HayateRustUllbcHeap.literal (.text "WHIR hash serialization")

theorem unwrap (got : Captured buf msg)
    (three : mem (.localSlot 3) = owner .shake [])
    (res : mem (.localSlot 21) = owned msg)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 17 mem s r) :
    Advanced base a buf read 17 r := by
  let m := afterMoves 17 (replace mem (.localSlot 21) (owned msg))
  have moved : moves method 17 mem = some (request method 17 [owned msg,message],m) := by
    conv => lhs; rw [← overwrite res]
    rfl
  have ok : response codec p read s method 17 m [owned msg,message] =
      some (⟨.vector (encode msg),[]⟩,s) := rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved ok (changed := m) rfl
  refine ⟨?_,trivial⟩
  rw [pos,heap]
  exact Frame.vector got three rfl
theorem deref (got : Captured buf msg)
    (three : mem (.localSlot 3) = owner .shake [])
    (vec : mem (.localSlot 20) = .vector (encode msg))
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 19 mem s r) :
    Advanced base a buf read 19 r := by
  let m := afterMoves 19 mem
  have moved : moves method 19 mem = some (request method 19 [ptr 20],m) := by
    rfl
  have slot : m (.localSlot 20) = .vector (encode msg) := vec
  obtain ⟨ans,changed,used,eff,heap,pos,_⟩ := replied (by decide +kernel) ran moved
  change (HayateRustUllbcVectors.eval m .deref [ptr 20]).map (fun x => (x,s)) =
    some (ans,r.state) at used
  simp only [ptr,rootAt,HayateRustUllbcVectors.eval,HayateRustUllbcVectors.borrowed,
    HayateRustUllbcVectors.items,Address.load,slot,Datum.present,Option.bind_eq_bind,
    Option.bind_some,encode,List.length_map] at used
  split at used <;> try contradiction
  cases (Prod.mk.inj (Option.some.inj used)).1
  cases eff
  refine ⟨?_,trivial⟩
  rw [pos,heap]
  refine Frame.borrow got three vec rfl ?_
  rw [List.length_map]
  rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPlainVector
