module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcManifestSites

@[expose] public section
/-!
# Read the four array guards and the parent return tag
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcManifestGuards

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
set_option maxHeartbeats 3200000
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
variable {n₀ d₀ : Nat} {bytes : Bytes}
open HayateRustUllbcParameterServices (stringValue)
open HayateRustUllbcExit (branch)
open HayateRustUllbcForwardArguments (AtCall)
open HayateRustUllbcContextFrame (afterMoves)
open HayateRustUllbcDigestReturns (relocated)
open HayateRustUllbcForwardChoice (proceed)
variable {idx size : Nat} {expected dg : Output}

open HayateRustUllbcFixedDrops (Owned)
open HayateRustUllbcPathData (Tree path path_owned owned_value)
open HayateRustUllbcExit (success)
open HayateRustUllbcVectors (items)
variable {row : List Datum} {ds : List Output}
open HayateRustUllbcStackedServices renaming bytes → wordArray
open HayateRustUllbcDigestAdapters (field as_ref)
open TranscriptFrame (littleEndian)
open HayateRustUllbcTargets (implementation)
open HayateRustUllbcWriteback (reply reply_iff)

open HayateRustUllbcManifestFrame
variable {x : Input}

open HayateRustUllbcManifestSites (located)
open HayateRustUllbcBlock (beforeExit)
open HayateRustUllbcBranchReads (Agrees read_slot return_tag)
open HayateRustUllbcCapture (capture Segment captured)
open HayateRustUllbc (Panic)
open HayateRustMir (Register)
variable {reg tags : Register} {svc : Service} {seg : Segment}

def Required (j : Nat) (reg tags : Register) :=
  match j with
  | 0 => reg 15 = 1
  | 2 => reg 18 = 1
  | 4 => reg 21 = 1
  | 6 => reg 24 = 1
  | 12 => tags 0 = 0
  | _ => True

theorem assertion {test : Operand} {reason : Panic} (direct : test.direct = some d)
    (go : leave cleanup (checked method) mem (.check test true reason j k) = some (pc,out))
    (ok : reg d = 1) :
    Agrees method mem reg tags (.check test true reason j k) := by
  intro e n eq found
  have same := read_slot direct (HayateRustUllbcExit.asserted go).2
  cases Option.some.inj (direct.symm.trans eq)
  cases found.symm.trans same
  exact ok

theorem at_end (go : leave cleanup (checked method) mem .ret = some (pc,out))
    (ok : tags 0 = 0) :
    Agrees method mem reg tags .ret := by
  intro verified n tag
  rw [verified] at go
  rw [return_tag go] at tag
  cases tag
  exact ok

theorem agree (hit : source method bb.number = some bb)
    (stage : Phase x base mem ds (some bb.number))
    (ran : capture svc cleanup method bb mem = some seg)
    (ready : Required bb.number reg tags) :
    Agrees method (beforeExit method bb seg.last) reg tags bb.exit := by
  have go := (captured ran).2
  rcases located hit (live stage) with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact assertion (d := 15) rfl go ready
  · exact assertion (d := 18) rfl go ready
  · exact assertion (d := 21) rfl go ready
  · exact assertion (d := 24) rfl go ready
  · trivial
  · trivial
  exact at_end go ready

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcManifestGuards
