module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcParameterControl
public import FormalProof4FHE.HasteBoots.HayateRustUllbcFixedTags

@[expose] public section
/-!
# Use a common statement for the two parameter digest frames
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcParameterFrame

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
open HayateRustUllbcLength (targets destination)
open HayateRustUllbcPhases (instructions phases Phase)
open HayateRustUllbcTableState (noTrailer)
open HayateRustReturnValues (target)
open HayateRustMir (SiteRef Instruction Poll Register Rhs)
open HayateRustUllbcForwardSites (emit)

open HayateRustUllbcEval (tagOrBits)
open HayateRustUllbcCapture (collect capture captured Segment Write)
open HayateRustUllbcBlock (beforeExit tick)
open HayateRustUllbcBranchReads (Agrees)
open HayateRustUllbcSchedule (clear)
open HayateRustUllbcFixedSites (Stage Watch passing external)
variable {reg : Register} {ref : SiteRef} {op : Instruction} {ph : Phase}
open HayateRustUllbcParameterSites
open HayateRustUllbcParameterControl (checks instruction observed_at)
open HayateRustUllbcFixedTags (same_block)
open HayateRustUllbcLeafTests (matches_slot)
variable {svc : Service} {writes : List Write} {seg : Segment} {rhs : Rhs}

def slot (i : Nat) : Nat := if i = 71 then 13 else 3

def Input (codec : Codec) (i : Nat) (base : Heap) (a : Address) (buf : Buffers) (msg : Bytes) :=
  if i = 71 then HayateRustUllbcMatrixFrame.Serializes codec base a msg
  else Encoded codec i base a buf ∧ Captured buf msg

def Frame (i : Nat) (base : Heap) (a : Address) (buf : Buffers) (msg : Bytes)
    (read : Read) (pc : Option Nat) (mem : Heap) :=
  if i = 71 then HayateRustUllbcMatrixFrame.Frame base a msg read pc mem
  else HayateRustUllbcPlainFrame.Frame base a buf read pc mem

def Recorded (r : Next S) (i j : Nat) (vs : List Datum) (ans : Reply) :=
  ∃ after, r.receipt = some ⟨after,request i j vs,ans⟩

def marked (i j : Nat) (msg : Bytes) (read : Read) (r : Next S) : Prop :=
  match i,j with
  | 142,0 | 71,8 => Recorded r i j [] ⟨owner .shake [],[]⟩
  | 142,11 | 142,22 | 71,13 =>
    ∃ d, Recorded r i j [ptr (slot i),view d msg.length] (update .shake msg (.tuple []))
  | 142,18 | 71,15 =>
    Recorded r i j [ptr (slot i)] (update .shake [] (digest (read .shake msg)))
  | _,_ => True

def Advanced (i : Nat) (base : Heap) (a : Address) (buf : Buffers) (msg : Bytes)
    (read : Read) (j : Nat) (r : Next S) :=
  Frame i base a buf msg read r.pc r.heap ∧ marked i j msg read r

theorem initial (sel : Selected i) :
    Frame i base a buf msg read (some 0) (enter i base [.pointer a none]) := by
  rcases cases_of sel with rfl|rfl
  · exact HayateRustUllbcPlainExecution.initial
  exact HayateRustUllbcMatrixExecution.initial

theorem final (sel : Selected i) (input : Input codec i base a buf msg)
    (done : Frame i base a buf msg read none post) :
    post (.localSlot 0) = digest (read .shake msg) := by
  rcases cases_of sel with rfl|rfl
  · change HayateRustUllbcPlainFrame.Frame base a buf read none post at done
    have cap : Captured buf msg := input.2
    cases done with
    | done got eq => rw [← got.unique cap]; exact eq
  change HayateRustUllbcMatrixFrame.Frame base a msg read none post at done
  cases done with
  | done zero => exact zero
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcParameterFrame
