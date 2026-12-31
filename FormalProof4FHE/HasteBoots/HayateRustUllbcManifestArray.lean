module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcManifestDirect

@[expose] public section
/-!
# Resolve the bounded product parameters
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcManifestArray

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

theorem body2 (st : Stored x base) (alive : Live x base mem)
    (ix : mem (.localSlot 14) = .bits 0) :
    (raw method 2).body.foldlM step mem =
      some (edit mem [(38,x.ref 6),(13,x.ref 6),(16,.vacant),(17,.vacant),(17,.bits 1),(18,.bits 1)]) := by
  have c6 := copied (dst := 38) (ty := 18763) (v := x.ref 6)
    (array_field st alive 109384 19319 ix rfl rfl) rfl
  change (step mem (.assign (.slot 38 18763) (.use (.copy (indexedAt 14 109384 19319)) false)) >>=
    ((raw method 2).body.drop 1).foldlM step) = _
  rw [c6,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem index0 (st : Stored x base) (fr : Six x base mem)
    (ix : mem (.localSlot 14) = .bits 0)
    (ran : block h cleanup method (raw method 2) mem s = some r) :
    Advanced x base ds 2 r := by
  rw [block,body2 st fr.toLive ix] at ran
  cases ran
  refine ⟨rfl,.seven ⟨⟨⟨?_,fr.arg⟩,fr.first₀,fr.second,fr.third,fr.fourth,fr.fifth,fr.sixth⟩,rfl⟩ rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem body4 (st : Stored x base) (alive : Live x base mem)
    (ix : mem (.localSlot 17) = .bits 1) :
    (raw method 4).body.foldlM step mem =
      some (edit mem [(39,x.ref 7),(16,x.ref 7),(19,.vacant),(20,.vacant),(20,.bits 2),(21,.bits 1)]) := by
  have c7 := copied (dst := 39) (ty := 18265) (v := x.ref 7)
    (array_field st alive 109385 18283 ix rfl rfl) rfl
  change (step mem (.assign (.slot 39 18265) (.use (.copy (indexedAt 17 109385 18283)) false)) >>=
    ((raw method 4).body.drop 1).foldlM step) = _
  rw [c7,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem index1 (st : Stored x base) (fr : Seven x base mem)
    (ix : mem (.localSlot 17) = .bits 1)
    (ran : block h cleanup method (raw method 4) mem s = some r) :
    Advanced x base ds 4 r := by
  rw [block,body4 st fr.toLive ix] at ran
  cases ran
  refine ⟨rfl,.eight ⟨⟨⟨⟨?_,fr.arg⟩,fr.first₀,fr.second,fr.third,fr.fourth,fr.fifth,fr.sixth⟩,fr.seventh⟩,rfl⟩ rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem body6 (st : Stored x base) (alive : Live x base mem)
    (ix : mem (.localSlot 20) = .bits 2) :
    (raw method 6).body.foldlM step mem =
      some (edit mem [(40,x.ref 8),(19,x.ref 8),(22,.vacant),(23,.vacant),(23,.bits 3),(24,.bits 1)]) := by
  have c8 := copied (dst := 40) (ty := 18266) (v := x.ref 8)
    (array_field st alive 109386 11958 ix rfl rfl) rfl
  change (step mem (.assign (.slot 40 18266) (.use (.copy (indexedAt 20 109386 11958)) false)) >>=
    ((raw method 6).body.drop 1).foldlM step) = _
  rw [c8,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem index2 (st : Stored x base) (fr : Eight x base mem)
    (ix : mem (.localSlot 20) = .bits 2)
    (ran : block h cleanup method (raw method 6) mem s = some r) :
    Advanced x base ds 6 r := by
  rw [block,body6 st fr.toLive ix] at ran
  cases ran
  refine ⟨rfl,.nine ⟨⟨⟨⟨⟨?_,fr.arg⟩,fr.first₀,fr.second,fr.third,fr.fourth,fr.fifth,fr.sixth⟩,fr.seventh⟩,fr.eighth⟩,rfl⟩ rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcManifestArray
