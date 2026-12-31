module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcStackedSuccess
public import FormalProof4FHE.HasteBoots.HayateRustUllbcStackedHash

@[expose] public section
/-!
# Hash the stacked domain label and the nested matrix digest
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcStackedPrefix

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
open HayateRustUllbcStackedFrame
variable {x : Input}
open HayateRustUllbcStackedHash (absorb reset local_slice local_digest)

theorem create (alive : Live x base mem) (two : mem (.localSlot 2) = digest z)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 9 mem s r) :
    Advanced x base z read 9 r := by
  let m := movedHeap 9 mem
  have moved : moves method 9 mem = some (request method 9 [],m) := rfl
  have ok : response codec p read s method 9 m [] = some (⟨owner .shake [],[]⟩,s) := rfl
  obtain ⟨heap,pos,event⟩ := assigned_result (by decide +kernel) ran moved ok (changed := m) rfl
  refine ⟨pos,?_,⟨m,event⟩⟩
  rw [pos,heap]
  refine Phase.new ⟨?_,alive.arg⟩ two rfl
  intro q
  refine Eq.trans ?_ (alive.im q)
  cases q <;> rfl

theorem label (alive : Live x base mem) (two : mem (.localSlot 2) = digest z)
    (hash : mem (.localSlot 11) = owner .shake [])
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 13 mem s r) :
    Advanced x base z read 13 r := by
  let m := movedHeap 13 mem
  have moved : moves method 13 mem = some (request method 13 [ptr 11,view 44 36],m) := rfl
  have buf : m (.localSlot 44) = .array (encode tag) := rfl
  obtain ⟨heap,pos,event⟩ := absorb (by decide +kernel) rfl ran moved
    (show m (.localSlot 11) = _ from hash) (local_slice buf rfl)
  refine ⟨pos,?_,⟨m,event⟩⟩
  rw [pos,heap]
  refine Phase.tagged ⟨?_,alive.arg⟩ two rfl
  intro q
  refine Eq.trans ?_ (alive.im q)
  cases q <;> rfl

theorem digest_view (alive : Live x base mem) (two : mem (.localSlot 2) = digest z)
    (hash : mem (.localSlot 11) = owner .shake tag)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 16 mem s r) :
    Advanced x base z read 16 r := by
  let m := movedHeap 16 mem
  have moved : moves method 16 mem = some (request method 16 [ptr 2],m) := rfl
  have ok : response codec p read s method 16 m [ptr 2] = some (⟨viewDigest,[]⟩,s) := by
    change ((HayateRustUllbcDigestAdapters.view m [ptr 2]).map
      (fun v => (⟨v,[]⟩ : Reply))).map (fun v => (v,s)) = _
    rw [ptr,as_ref]
    rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved ok (changed := m) rfl
  refine ⟨pos,?_,trivial⟩
  rw [pos,heap]
  refine Phase.borrowed ⟨?_,alive.arg⟩ two hash rfl rfl
  intro q
  refine Eq.trans ?_ (alive.im q)
  cases q <;> rfl

theorem digest_bytes (alive : Live x base mem) (two : mem (.localSlot 2) = digest z)
    (hash : mem (.localSlot 11) = owner .shake tag) (ref₀ : mem (.localSlot 18) = ptr 11)
    (v : mem (.localSlot 20) = viewDigest)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 18 mem s r) :
    Advanced x base z read 18 r := by
  let m := movedHeap 18 (replace (replace mem (.localSlot 18) (ptr 11)) (.localSlot 20) viewDigest)
  have moved : moves method 18 mem = some (request method 18 [ptr 11,viewDigest],m) := by
    conv => lhs; rw [← overwrite v,← overwrite ref₀]
    rfl
  obtain ⟨heap,pos,event⟩ := absorb (by decide +kernel) rfl ran moved
    (show m (.localSlot 11) = _ from hash) (local_digest (show m (.localSlot 2) = _ from two))
  refine ⟨pos,?_,⟨m,event⟩⟩
  rw [pos,heap]
  refine Phase.chained ⟨?_,alive.arg⟩ rfl
  intro q
  refine Eq.trans ?_ (alive.im q)
  cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcStackedPrefix
