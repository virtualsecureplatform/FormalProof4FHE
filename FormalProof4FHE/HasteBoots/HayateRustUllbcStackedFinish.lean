module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcStackedPrefix
public import FormalProof4FHE.HasteBoots.HayateRustUllbcStackedDimensions

@[expose] public section
/-!
# Absorb both little-endian words and preserve the wrapped digest through cleanup
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcStackedFinish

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

theorem absorb_vars (alive : Live x base mem)
    (hash : mem (.localSlot 11) = owner .shake (material z))
    (ref₀ : mem (.localSlot 23) = ptr 11) (v : mem (.localSlot 27) = wordArray x.vars)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 20 mem s r) :
    Advanced x base z read 20 r := by
  let m := movedHeap 20 (replace mem (.localSlot 23) (ptr 11))
  have moved : moves method 20 mem = some (request method 20 [ptr 11,view 27 8],m) := by
    conv => lhs; rw [← overwrite ref₀]
    rfl
  have arr : m (.localSlot 27) = .array (encode (littleEndian 8 x.vars)) := v
  obtain ⟨heap,pos,event⟩ := absorb (by decide +kernel) rfl ran moved
    (show m (.localSlot 11) = _ from hash) (local_slice arr (by simp [littleEndian]))
  refine ⟨pos,?_,⟨m,event⟩⟩
  rw [pos,heap]
  refine Phase.sized ⟨?_,alive.arg⟩ rfl
  intro q
  refine Eq.trans ?_ (alive.im q)
  cases q <;> rfl

theorem absorb_width
    (hash : mem (.localSlot 11) = owner .shake (dimensions z x))
    (ref₀ : mem (.localSlot 31) = ptr 11) (v : mem (.localSlot 35) = wordArray x.width)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 22 mem s r) :
    Advanced x base z read 22 r := by
  let m := movedHeap 22 (replace mem (.localSlot 31) (ptr 11))
  have moved : moves method 22 mem = some (request method 22 [ptr 11,view 35 8],m) := by
    conv => lhs; rw [← overwrite ref₀]
    rfl
  have arr : m (.localSlot 35) = .array (encode (littleEndian 8 x.width)) := v
  obtain ⟨heap,pos,event⟩ := absorb (by decide +kernel) rfl ran moved
    (show m (.localSlot 11) = _ from hash) (local_slice arr (by simp [littleEndian]))
  refine ⟨pos,?_,⟨m,event⟩⟩
  rw [pos,heap]
  exact Phase.full rfl

theorem finish (hash : mem (.localSlot 11) = owner .shake (messageOf z x))
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 23 mem s r) :
    Advanced x base z read 23 r := by
  let m := movedHeap 23 mem
  have moved : moves method 23 mem = some (request method 23 [ptr 11],m) := rfl
  obtain ⟨heap,pos,event⟩ := reset (by decide +kernel) rfl ran moved
    (show m (.localSlot 11) = _ from hash)
  refine ⟨pos,?_,⟨m,event⟩⟩
  rw [pos,heap]
  exact Phase.reset rfl

theorem release (safe : SafeDrop cleanup)
    (answer : mem (.localSlot 38) = digest (result read z x))
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 24 mem s r) :
    Advanced x base z read 24 r := by
  let m := edit mem [(38,digest (result read z x)),(39,.vacant),(38,.vacant),
    (0,mapped (result read z x)),(38,.vacant)]
  have term : (raw method 24).exit = .drop (.slot 11 1664) 1591 25 3 := rfl
  have body : (raw method 24).body.foldlM step mem = some m := by
    conv => lhs; rw [← overwrite answer]
    rfl
  obtain ⟨pos,_,glue,eff⟩ := HayateRustUllbcPlainDestructors.dropped ran term body rfl
  refine ⟨pos,?_,trivial⟩
  rw [pos]
  exact Phase.dropped ((safe glue eff).trans rfl)

theorem returned (zero : mem (.localSlot 0) = mapped (result read z x))
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 25 mem s r) :
    Advanced x base z read 25 r := by
  let m := replace mem (.localSlot 0) (mapped (result read z x))
  let last := edit m [(11,.vacant),(2,.vacant),(43,.vacant),(42,.vacant),(41,.vacant),
    (40,.vacant),(7,.vacant),(1,.vacant),(45,.vacant),(44,.vacant)]
  have ex : r = ⟨none,last,s,none⟩ := by
    apply Option.some.inj
    rw [← ran]
    conv => lhs; rw [← overwrite zero]
    rfl
  rw [ex]
  exact ⟨rfl,Phase.done rfl,trivial⟩

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcStackedFinish
