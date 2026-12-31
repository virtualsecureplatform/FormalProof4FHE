module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcMatrixWrapper

@[expose] public section
/-!
# Check the six entry operations and the two Result return operations
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcMatrixEvents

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

open HayateRustUllbcForwardFrames (raw)
open HayateRustUllbcForwardArguments (AtCall)
open HayateRustUllbcForwardChoice (proceed)
open HayateRustUllbcDigestReturns (relocated)
open HayateRustUllbcStack (Frame)
open HayateRustUllbcWriteback (reply reply_iff)
open HayateRustUllbcTargets (implementation)
open HayateRustUllbcPhases (Phase instructions phases)
open HayateRustMir (SiteRef Instruction Register Rhs)
open HayateRustReturnValues (target)
open HayateRustUllbcCapture (Segment capture captured collect)
open HayateRustUllbcBlock (beforeExit tick)
variable {svc : Service} {seg : Segment} {ph : Phase} {op : Instruction}
    {ref : SiteRef} {rhs : Rhs} {reg tags : Register} {last : Heap}
open HayateRustUllbcMatrixWrapper (method wrapped blocks)
open HayateRustUllbcLeafTests (matches_slot)
open HayateRustUllbcBranchReads (Agrees)

inductive At : BasicBlock → Nat → Instruction → Prop
  | setup {k d : Nat} {rhs : Rhs} (lt : k < 4) : At (raw method 0) k (.put d rhs)
  | digest : At (raw method 0) 4 (.visit ⟨1,0,0⟩)
  | saved {rhs : Rhs} : At (raw method 0) 5 (.put 2 rhs)
  | result {rhs : Rhs} : At (raw method 2) 0 (.put 0 rhs)
  | marker : At (raw method 2) 1 (.visit ⟨2,0,4⟩)

theorem instruction (hit : source method bb.number = some bb)
    (pos : (instructions method bb)[k]? = some op) : At bb k op := by
  have lt := (List.getElem?_eq_some_iff.mp pos).choose
  rcases blocks hit with rfl|rfl
  · change k < 6 at lt
    have choices : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases choices with rfl|rfl|rfl|rfl|rfl|rfl <;> cases pos <;>
      first | exact .setup (by decide) | exact .digest | exact .saved
  change k < 2 at lt
  have choices : k = 0 ∨ k = 1 := by omega
  rcases choices with rfl|rfl <;> cases pos
  · exact .result
  exact .marker

theorem emit (phase : (phases method (raw method 2))[1]? = some ph) :
    ph.action = .emit := by
  cases phase
  rfl

theorem marker (hit : source method bb.number = some bb)
    (pos : (instructions method bb)[k]? = some (.visit ref)) {name : String}
    (foreign : target method ref = .foreign name) :
    bb = raw method 2 ∧ k = 1 ∧ ref = ⟨2,0,4⟩ := by
  cases instruction hit pos with
  | digest => contradiction
  | marker => exact ⟨rfl,rfl,rfl⟩

theorem callee (hit : source method bb.number = some bb)
    (pos : (instructions method bb)[k]? = some (.visit ref))
    (body : target method ref = .body j) :
    bb = raw method 0 ∧ k = 4 ∧ ref = ⟨1,0,0⟩ ∧ j = matrixDigest.id := by
  cases instruction hit pos with
  | digest => cases body; exact ⟨rfl,rfl,rfl,rfl⟩
  | marker => contradiction

theorem agreed (slot : mem (.localSlot 2) = digest z) (flag : tags 0 = 0)
    (reads : capture svc cleanup method (raw method 2) mem = some seg) :
    Agrees method (beforeExit method (raw method 2) seg.last) reg tags (raw method 2).exit := by
  intro _ n same
  rw [HayateRustUllbcMatrixWrapper.observed slot reads] at same
  cases same
  exact flag

theorem no_trailer (hit : source method bb.number = some bb)
    (trail : siteHooks method bb.number = .trailer ref) : False := by
  rcases blocks hit with rfl|rfl <;> contradiction

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcMatrixEvents
