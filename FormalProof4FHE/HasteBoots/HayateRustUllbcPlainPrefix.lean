module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPlainSetup

@[expose] public section
/-!
# Read the bincode result and borrow the written prefix on success
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPlainPrefix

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

def tested (len : Option Nat) (mem : Heap) :=
  edit mem [(9,.vacant),(6,.vacant),(5,.vacant),(10,.bits (if len.isSome then 0 else 1)),(10,.vacant)]

def fork : Option Nat → Nat
  | some _ => 8
  | none => 9

theorem test (h : Written base a buf mem len data)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 7 mem s r) :
    Advanced base a buf read 7 r := by
  let m := replace mem (.localSlot 4) (lengthResult len)
  have eq : r = ⟨some (fork len),tested len m,s,none⟩ := by
    apply Option.some.inj
    rw [← ran]
    conv => lhs; rw [← overwrite h.four]
    dsimp only [m]
    cases len <;> rfl
  have vis : Visible base (tested len m) := by
    apply h.vis.change
    intro q
    cases q <;> rfl
  have w : Written base a buf (tested len m) len data :=
    ⟨⟨⟨vis,h.one⟩,h.three⟩,h.two,rfl,h.got,h.size⟩
  refine ⟨?_,trivial⟩
  rw [eq]
  cases len with
  | none => exact Frame.error w
  | some n => exact Frame.prefix w
def rangeArgs (n : Nat) := [ptr 2,Datum.data 616 none [.bits n]]

theorem index (h : Written base a buf mem (some n) data)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 8 mem s r) :
    Advanced base a buf read 8 r := by
  let m := afterMoves 8 (replace mem (.localSlot 4) (lengthResult (some n)))
  have moved : moves method 8 mem = some (request method 8 (rangeArgs n),m) := by
    conv => lhs; rw [← overwrite h.four]
    rfl
  obtain ⟨ans,changed,got,eff,heap,pos,_⟩ := replied (by decide +kernel) ran moved
  change (if n ≤ 2048 then some (⟨view 2 n,[]⟩ : Reply) else none).map (fun x => (x,s)) =
    some (ans,r.state) at got
  split at got <;> try contradiction
  rename_i fits
  cases (Prod.mk.inj (Option.some.inj got)).1
  cases eff
  have vis : Visible base m := by
    apply h.vis.change
    intro q
    cases q <;> rfl
  refine ⟨?_,trivial⟩
  rw [pos,heap]
  exact Frame.slice (data := data)
    ⟨⟨⟨vis.write _ _,h.one⟩,h.three⟩,h.two,rfl,h.got,h.size⟩ fits rfl rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPlainPrefix
