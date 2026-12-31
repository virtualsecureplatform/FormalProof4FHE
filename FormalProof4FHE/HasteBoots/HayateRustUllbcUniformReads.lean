module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUniformState

@[expose] public section
/-!
# Reading the final stage in its own borrowed frame
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcUniformReads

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


open HayateRustUllbcUniformFrame
open HayateRustUllbcParameterServices (remaining takeOne)
variable {x : Test} {f : Side}
open HayateRustUllbcUniformState

open HayateRustUllbcRvalue (assign evaluate ascribe)
open HayateRustUllbcMove (take)

def roleField (k ty : Nat) : Place :=
  .field (.deref (.slot 1 50180) 5587) (.adt 116 none) k ty

theorem final_field (st : Stored .role2 x base) (alive : LiveFrame x base mem) (k ty : Nat)
    (get : [x.ref 0,x.ref 1,x.ref 2,x.ref 3,x.ref 4,x.ref 5][k]? = some v) (ok : v.present = some v) :
    HayateRustUllbcHeap.read mem (roleField k ty) = some v := by
  have p : HayateRustUllbcHeap.address mem (roleField k ty) =
      some (.field (address push x.key) (.adt 116 none) k) := by
    rw [← overwrite alive.arg]
    rfl
  have h := alive.im.load x.key
  unfold Stored at st
  rw [st,Option.map_some] at h
  rw [HayateRustUllbcHeap.read,p,Option.bind_eq_bind,Option.bind_some,Address.load,h]
  change [x.ref 0,x.ref 1,x.ref 2,x.ref 3,x.ref 4,x.ref 5][k]?.bind Datum.present = _
  rw [get,Option.bind_some,ok]

theorem copied {c : Bool} {p₀ : Place} {dst ty : Nat} (hit : HayateRustUllbcHeap.read mem p₀ = some v)
    (cast : ascribe ty (.use (.copy p₀) c) v = some v) :
    step mem (.assign (.slot dst ty) (.use (.copy p₀) c)) =
      some (replace mem (.localSlot dst) v) := by
  have taken : take mem (.copy p₀) = some (v,mem) := by
    change (HayateRustUllbcHeap.read mem p₀).bind (fun x => some (x,mem)) = _
    rw [hit]
    rfl
  rw [step,assign,evaluate,taken]
  simp only [Option.bind_eq_bind,Option.bind_some,Place.ty,cast]
  rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcUniformReads
