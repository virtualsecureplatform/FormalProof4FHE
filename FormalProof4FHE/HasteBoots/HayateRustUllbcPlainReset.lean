module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPlainVector

@[expose] public section
/-!
# Join the encoding branches, reset SHAKE and preserve the returned digest
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPlainReset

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
open HayateRustUllbcFixedBorrows (cleared)
theorem joined (loc : j = 16 ∨ j = 25)
    (got : Captured buf msg) (three : mem (.localSlot 3) = owner .shake msg)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method j mem s r) :
    Advanced base a buf read j r := by
  let post := if j = 16 then cleared mem 8 4 else replace mem (.localSlot 20) .vacant
  have eq : r = ⟨some 18,post,s,none⟩ := by
    apply Option.some.inj
    rw [← ran]
    unfold post
    rcases loc with rfl|rfl <;>
      rfl
  rw [eq]
  rcases loc with rfl|rfl <;> exact ⟨Frame.reset got three,trivial⟩

theorem reset (got : Captured buf msg)
    (three : mem (.localSlot 3) = owner .shake msg)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 18 mem s r) :
    Advanced base a buf read 18 r := by
  let m := afterMoves 18 mem
  have moved : moves method 18 mem = some (request method 18 [ptr 3],m) := rfl
  let ans := update .shake [] (digest (read .shake msg))
  have load : (rootAt 3).load m = some (owner .shake msg) := by
    rw [rootAt,Address.load,show m (.localSlot 3) = _ from three]
    rfl
  have result : HayateRustUllbcHashState.eval read m .shake .reset [ptr 3] = some ans :=
    reset_iff.mpr ⟨msg,load,rfl⟩
  have ok : response codec p read s method 18 m [ptr 3] = some (ans,s) := by
    change (HayateRustUllbcHashState.eval read m .shake .reset [ptr 3]).map (fun x => (x,s)) = _
    rw [result]
    rfl
  have write : effects m [ptr 3] ans.changes =
      some (replace m (.localSlot 3) (owner .shake [])) := effect_iff.mpr rfl
  obtain ⟨heap,pos,event⟩ := assigned_result (by decide +kernel) ran moved ok write
  refine ⟨?_,⟨msg,got,m,event⟩⟩
  rw [pos,heap]
  exact Frame.drop got rfl
theorem cleanup_hash (safe : SafeDrop cleanup) (got : Captured buf msg)
    (zero : mem (.localSlot 0) = digest (read .shake msg))
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 20 mem s r) :
    Advanced base a buf read 20 r := by
  let m := replace mem (.localSlot 32) .vacant
  have term : (raw method 20).exit = .drop (.slot 3 1664) 1591 26 5 := rfl
  have body : (raw method 20).body.foldlM step mem = some m := rfl
  obtain ⟨pc,_,glue,eff⟩ := HayateRustUllbcPlainDestructors.dropped ran term body rfl
  refine ⟨?_,trivial⟩
  rw [pc]
  exact Frame.last got ((safe glue eff).trans zero)

theorem result (got : Captured buf msg)
    (zero : mem (.localSlot 0) = digest (read .shake msg))
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 26 mem s r) :
    Advanced base a buf read 26 r := by
  let m := replace mem (.localSlot 0) (digest (read .shake msg))
  have eq : r = ⟨none,cleared (cleared m 3 2) 10 1,s,none⟩ := by
    apply Option.some.inj
    rw [← ran]
    conv => lhs; rw [← overwrite zero]
    rfl
  rw [eq]
  exact ⟨Frame.done got rfl,trivial⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPlainReset
