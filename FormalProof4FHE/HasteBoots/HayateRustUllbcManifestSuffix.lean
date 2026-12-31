module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcManifestDirect

@[expose] public section
/-!
# Resolve the last product and the six nested references
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcManifestSuffix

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
open HayateRustUllbcManifestReads (fieldAt nestedAt indexedAt mirror_field group_field array_field copied)

theorem prefix8 (st : Stored x base) (alive : Live x base mem)
    (ix : mem (.localSlot 23) = .bits 3) :
    ((raw method 8).body.take 23).foldlM step mem =
      some (edit mem [(41,x.ref 9),(22,x.ref 9),(25,.vacant),(42,x.ref 10),(25,x.ref 10),(26,.vacant),
    (43,x.ref 11),(26,x.ref 11),(27,.vacant),(44,x.ref 12),(27,x.ref 12),(28,.vacant),
    (45,x.ref 13),(28,x.ref 13),(29,.vacant),(46,x.ref 14),(29,x.ref 14),(30,.vacant),
    (47,x.ref 15),(30,x.ref 15),(31,.vacant),(48,x.ref 16),(31,x.ref 16)]) := by
  have c9 := copied (dst := 41) (ty := 18267) (v := x.ref 9)
    (array_field st alive 109387 18287 ix rfl rfl) rfl
  change (step mem (.assign (.slot 41 18267) (.use (.copy (indexedAt 23 109387 18287)) false)) >>=
    (((raw method 8).body.take 23).drop 1).foldlM step) = _
  rw [c9,Option.bind_eq_bind,Option.bind_some]
  let m10 := edit mem [(41,x.ref 9),(22,x.ref 9),(25,.vacant)]
  have a10 : Live x base m10 := ⟨HayateRustUllbcGroupFields.edited alive.im _,alive.arg⟩
  have c10 := copied (dst := 42) (ty := 18268) (v := x.ref 10)
    (mirror_field st a10 7 19324 rfl) rfl
  change (step m10 (.assign (.slot 42 18268) (.use (.copy (fieldAt 7 19324)) false)) >>=
    (((raw method 8).body.take 23).drop 4).foldlM step) = _
  rw [c10,Option.bind_eq_bind,Option.bind_some]
  let m11 := edit m10 [(42,x.ref 10),(25,x.ref 10),(26,.vacant)]
  have a11 : Live x base m11 := ⟨HayateRustUllbcGroupFields.edited a10.im _,alive.arg⟩
  have c11 := copied (dst := 43) (ty := 18765) (v := x.ref 11)
    (group_field st a11 0 19325 rfl rfl) rfl
  change (step m11 (.assign (.slot 43 18765) (.use (.copy (nestedAt 0 19325)) false)) >>=
    (((raw method 8).body.take 23).drop 7).foldlM step) = _
  rw [c11,Option.bind_eq_bind,Option.bind_some]
  let m12 := edit m11 [(43,x.ref 11),(26,x.ref 11),(27,.vacant)]
  have a12 : Live x base m12 := ⟨HayateRustUllbcGroupFields.edited a11.im _,alive.arg⟩
  have c12 := copied (dst := 44) (ty := 18767) (v := x.ref 12)
    (group_field st a12 1 19326 rfl rfl) rfl
  change (step m12 (.assign (.slot 44 18767) (.use (.copy (nestedAt 1 19326)) false)) >>=
    (((raw method 8).body.take 23).drop 10).foldlM step) = _
  rw [c12,Option.bind_eq_bind,Option.bind_some]
  let m13 := edit m12 [(44,x.ref 12),(27,x.ref 12),(28,.vacant)]
  have a13 : Live x base m13 := ⟨HayateRustUllbcGroupFields.edited a12.im _,alive.arg⟩
  have c13 := copied (dst := 45) (ty := 18270) (v := x.ref 13)
    (group_field st a13 2 18292 rfl rfl) rfl
  change (step m13 (.assign (.slot 45 18270) (.use (.copy (nestedAt 2 18292)) false)) >>=
    (((raw method 8).body.take 23).drop 13).foldlM step) = _
  rw [c13,Option.bind_eq_bind,Option.bind_some]
  let m14 := edit m13 [(45,x.ref 13),(28,x.ref 13),(29,.vacant)]
  have a14 : Live x base m14 := ⟨HayateRustUllbcGroupFields.edited a13.im _,alive.arg⟩
  have c14 := copied (dst := 46) (ty := 18769) (v := x.ref 14)
    (group_field st a14 3 18293 rfl rfl) rfl
  change (step m14 (.assign (.slot 46 18769) (.use (.copy (nestedAt 3 18293)) false)) >>=
    (((raw method 8).body.take 23).drop 16).foldlM step) = _
  rw [c14,Option.bind_eq_bind,Option.bind_some]
  let m15 := edit m14 [(46,x.ref 14),(29,x.ref 14),(30,.vacant)]
  have a15 : Live x base m15 := ⟨HayateRustUllbcGroupFields.edited a14.im _,alive.arg⟩
  have c15 := copied (dst := 47) (ty := 18770) (v := x.ref 15)
    (group_field st a15 4 18294 rfl rfl) rfl
  change (step m15 (.assign (.slot 47 18770) (.use (.copy (nestedAt 4 18294)) false)) >>=
    (((raw method 8).body.take 23).drop 19).foldlM step) = _
  rw [c15,Option.bind_eq_bind,Option.bind_some]
  let m16 := edit m15 [(47,x.ref 15),(30,x.ref 15),(31,.vacant)]
  have a16 : Live x base m16 := ⟨HayateRustUllbcGroupFields.edited a15.im _,alive.arg⟩
  have c16 := copied (dst := 48) (ty := 18772) (v := x.ref 16)
    (group_field st a16 5 19327 rfl rfl) rfl
  change (step m16 (.assign (.slot 48 18772) (.use (.copy (nestedAt 5 19327)) false)) >>=
    (((raw method 8).body.take 23).drop 22).foldlM step) = _
  rw [c16,Option.bind_eq_bind,Option.bind_some]
  rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcManifestSuffix
