module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcManifestReads

@[expose] public section
/-!
# Collect the first six parameters in field order
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcManifestDirect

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

theorem body0 (st : Stored x base) (alive : Live x base mem) :
    (raw method 0).body.foldlM step mem =
      some (edit mem [(0,.vacant),(15,.vacant),(18,.vacant),(21,.vacant),(24,.vacant),(32,.vacant),
    (33,.vacant),(34,.vacant),(35,.vacant),(36,.vacant),(37,.vacant),(38,.vacant),
    (39,.vacant),(40,.vacant),(41,.vacant),(42,.vacant),(43,.vacant),(44,.vacant),
    (45,.vacant),(46,.vacant),(47,.vacant),(48,.vacant),(2,.vacant),(3,.vacant),
    (4,.vacant),(5,.vacant),(6,.vacant),(7,.vacant),(32,x.ref 0),(7,x.ref 0),
    (8,.vacant),(33,x.ref 1),(8,x.ref 1),(9,.vacant),(34,x.ref 2),(9,x.ref 2),
    (10,.vacant),(35,x.ref 3),(10,x.ref 3),(11,.vacant),(36,x.ref 4),(11,x.ref 4),
    (12,.vacant),(37,x.ref 5),(12,x.ref 5),(13,.vacant),(14,.vacant),(14,.bits 0),
    (15,.bits 1)]) := by
  let m0 := edit mem [(0,.vacant),(15,.vacant),(18,.vacant),(21,.vacant),(24,.vacant),(32,.vacant),
    (33,.vacant),(34,.vacant),(35,.vacant),(36,.vacant),(37,.vacant),(38,.vacant),
    (39,.vacant),(40,.vacant),(41,.vacant),(42,.vacant),(43,.vacant),(44,.vacant),
    (45,.vacant),(46,.vacant),(47,.vacant),(48,.vacant),(2,.vacant),(3,.vacant),
    (4,.vacant),(5,.vacant),(6,.vacant),(7,.vacant)]
  have a0 : Live x base m0 := ⟨HayateRustUllbcGroupFields.edited alive.im _,alive.arg⟩
  have c0 := copied (dst := 32) (ty := 7961) (v := x.ref 0)
    (mirror_field st a0 0 18773 rfl) rfl
  change (step m0 (.assign (.slot 32 7961) (.use (.copy (fieldAt 0 18773)) false)) >>=
    ((raw method 0).body.drop 29).foldlM step) = _
  rw [c0,Option.bind_eq_bind,Option.bind_some]
  let m1 := edit m0 [(32,x.ref 0),(7,x.ref 0),(8,.vacant)]
  have a1 : Live x base m1 := ⟨HayateRustUllbcGroupFields.edited a0.im _,alive.arg⟩
  have c1 := copied (dst := 33) (ty := 7962) (v := x.ref 1)
    (mirror_field st a1 1 18775 rfl) rfl
  change (step m1 (.assign (.slot 33 7962) (.use (.copy (fieldAt 1 18775)) false)) >>=
    ((raw method 0).body.drop 32).foldlM step) = _
  rw [c1,Option.bind_eq_bind,Option.bind_some]
  let m2 := edit m1 [(33,x.ref 1),(8,x.ref 1),(9,.vacant)]
  have a2 : Live x base m2 := ⟨HayateRustUllbcGroupFields.edited a1.im _,alive.arg⟩
  have c2 := copied (dst := 34) (ty := 7963) (v := x.ref 2)
    (mirror_field st a2 2 18776 rfl) rfl
  change (step m2 (.assign (.slot 34 7963) (.use (.copy (fieldAt 2 18776)) false)) >>=
    ((raw method 0).body.drop 35).foldlM step) = _
  rw [c2,Option.bind_eq_bind,Option.bind_some]
  let m3 := edit m2 [(34,x.ref 2),(9,x.ref 2),(10,.vacant)]
  have a3 : Live x base m3 := ⟨HayateRustUllbcGroupFields.edited a2.im _,alive.arg⟩
  have c3 := copied (dst := 35) (ty := 18256) (v := x.ref 3)
    (mirror_field st a3 3 19314 rfl) rfl
  change (step m3 (.assign (.slot 35 18256) (.use (.copy (fieldAt 3 19314)) false)) >>=
    ((raw method 0).body.drop 38).foldlM step) = _
  rw [c3,Option.bind_eq_bind,Option.bind_some]
  let m4 := edit m3 [(35,x.ref 3),(10,x.ref 3),(11,.vacant)]
  have a4 : Live x base m4 := ⟨HayateRustUllbcGroupFields.edited a3.im _,alive.arg⟩
  have c4 := copied (dst := 36) (ty := 19313) (v := x.ref 4)
    (mirror_field st a4 4 11943 rfl) rfl
  change (step m4 (.assign (.slot 36 19313) (.use (.copy (fieldAt 4 11943)) false)) >>=
    ((raw method 0).body.drop 41).foldlM step) = _
  rw [c4,Option.bind_eq_bind,Option.bind_some]
  let m5 := edit m4 [(36,x.ref 4),(11,x.ref 4),(12,.vacant)]
  have a5 : Live x base m5 := ⟨HayateRustUllbcGroupFields.edited a4.im _,alive.arg⟩
  have c5 := copied (dst := 37) (ty := 18762) (v := x.ref 5)
    (mirror_field st a5 5 19315 rfl) rfl
  change (step m5 (.assign (.slot 37 18762) (.use (.copy (fieldAt 5 19315)) false)) >>=
    ((raw method 0).body.drop 44).foldlM step) = _
  rw [c5,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem initial (st : Stored x base) (alive : Live x base mem)
    (ran : block h cleanup method (raw method 0) mem s = some r) :
    Advanced x base ds 0 r := by
  rw [block,body0 st alive] at ran
  cases ran
  refine ⟨rfl,.six ⟨⟨?_,alive.arg⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl⟩
  intro q
  refine Eq.trans ?_ (alive.im q)
  cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcManifestDirect
