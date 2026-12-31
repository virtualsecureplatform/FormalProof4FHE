module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcSlotFrame

@[expose] public section
/-!
# Bind the little-endian slot index and the SHAKE output
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcSlotFinish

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

open HayateRustUllbcStackedServices (span)
open HayateRustUllbcSlotFrame
variable {x : Input}
open HayateRustUllbcStackedHash (absorb reset local_slice digest_slice)
theorem encode_index (fr : Active x base read mem n)
    (st : Stored x base) (index : mem (.localSlot 13) = .bits n)
    (hash : mem (.localSlot 14) = owner .shake (material x))
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 17 mem s r) :
    Advanced x base read n 17 r := by
  have fits := Nat.lt_trans fr.lt st.fits
  let m := movedHeap 17 (replace mem (.localSlot 13) (.bits n))
  have moved : moves method 17 mem = some (request method 17 [.bits n],m) := by
    conv => lhs; rw [← overwrite index]
    change some (request method 17 [.bits (n % 2^64 % 2^64)],m) = _
    rw [Nat.mod_eq_of_lt fits,Nat.mod_eq_of_lt fits]
  have got : response codec p read s method 17 m [.bits n] = some (⟨wordArray n,[]⟩,s) := rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved got (changed := m) rfl
  refine ⟨pos,?_,trivial⟩
  rw [pos,heap]
  refine Phase.encoded ⟨⟨?_,fr.arg⟩,fr.seen,fr.iter,fr.lt⟩ hash rfl rfl
  intro q inuse
  refine Eq.trans ?_ (fr.im q inuse)
  cases q <;> rfl

theorem update_index (fr : Active x base read mem n)
    (hash : mem (.localSlot 14) = owner .shake (material x))
    (ref₀ : mem (.localSlot 26) = ptr 14) (v : mem (.localSlot 30) = wordArray n)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 18 mem s r) :
    Advanced x base read n 18 r := by
  let m := movedHeap 18 (replace mem (.localSlot 26) (ptr 14))
  have moved : moves method 18 mem = some (request method 18 [ptr 14,view 30 8],m) := by
    conv => lhs; rw [← overwrite ref₀]
    rfl
  have arr : m (.localSlot 30) = .array (encode (littleEndian 8 n)) := v
  obtain ⟨heap,pos,event⟩ := absorb (by decide +kernel) rfl ran moved
    (show m (.localSlot 14) = _ from hash) (local_slice arr (by simp [littleEndian]))
  refine ⟨pos,?_,⟨m,event⟩⟩
  rw [pos,heap]
  refine Phase.full ⟨⟨?_,fr.arg⟩,fr.seen,fr.iter,fr.lt⟩ rfl
  intro q inuse
  refine Eq.trans ?_ (fr.im q inuse)
  cases q <;> rfl

theorem finalize (fr : Active x base read mem n)
    (hash : mem (.localSlot 14) = owner .shake (messageOf x n))
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 19 mem s r) :
    Advanced x base read n 19 r := by
  let m := movedHeap 19 mem
  have moved : moves method 19 mem = some (request method 19 [ptr 14],m) := rfl
  obtain ⟨heap,pos,event⟩ := reset (by decide +kernel) rfl ran moved
    (show m (.localSlot 14) = _ from hash)
  refine ⟨pos,?_,⟨m,event⟩⟩
  rw [pos,heap]
  refine Phase.reset ⟨⟨?_,fr.arg⟩,fr.seen,fr.iter,fr.lt⟩ rfl rfl rfl
  intro q inuse
  refine Eq.trans ?_ (fr.im q inuse)
  cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcSlotFinish
