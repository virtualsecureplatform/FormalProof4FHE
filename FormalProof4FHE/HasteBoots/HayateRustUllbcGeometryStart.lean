module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGeometryFields

@[expose] public section
/-!
# The width and Config variables calls of trusted setup
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGeometryStart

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


open HayateRustUllbcGeometryServices (dimensions dims validWidth defined short variablesFor
  ownedArray successDims badWidth enumerated someItem noItem pair)
open HayateRustUllbcGeometryFrame
variable {x : Input}
open HayateRustUllbcGeometryState

open HayateRustUllbcGeometryFields
open HayateRustUllbcGeometryReject (Accept bad_width)

theorem moved (st : Stored x base) (fr : Live x base mem) :
    ∃ m, moves method 0 mem = some (request method 0 [x.ref 0],m) ∧ Live x base m := by
  rw [moves,body72_0 st fr]
  refine ⟨_,rfl,?_,fr.key,fr.cfg⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem first (st : Stored x base) (fr : Live x base mem)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 0 mem s r) :
    Advanced x base 0 0 r := by
  obtain ⟨m,sent,mid⟩ := moved st fr
  have got : response codec p read s method 0 m [x.ref 0] =
      some (⟨.bits x.width,[]⟩,s) := by
    change (HayateRustUllbcGeometryServices.matrixField m 1 [x.ref 0]).map _ = _
    rw [load_width st mid.im (by decide)]
    rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran sent got (changed := m) rfl
  unfold Advanced
  rw [heap,pos]
  refine ⟨rfl,.width ⟨⟨?_,mid.key,mid.cfg⟩,rfl⟩ rfl⟩
  intro q
  refine Eq.trans ?_ (mid.im q)
  cases q <;> rfl

theorem config_args (fr : ReadyFrame x base mem) :
    ∃ m, moves method 2 mem =
      some (request method 2 [.pointer x.cfg none,.bits x.width],m) ∧ ReadyFrame x base m := by
  rw [← overwrite fr.cfg,← overwrite fr.width]
  refine ⟨_,rfl,⟨?_,fr.key,rfl⟩,rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem config (st : Stored x base) (fr : ReadyFrame x base mem)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 2 mem s r)
    (ok : Valid x ∨ Accept (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup r.pc r.heap r.state) :
    Advanced x base 0 2 r := by
  obtain ⟨m,sent,mid⟩ := config_args fr
  obtain ⟨ans,out,got,eff,heap,pos,_⟩ := replied (by decide +kernel) ran sent
  change (HayateRustUllbcGeometryServices.configVars m
    [.pointer x.cfg none,.bits x.width]).map (fun x => (x,s)) = _ at got
  rw [load_config st mid.im,variablesFor] at got
  split at got
  · rename_i valid
    split at got
    · rename_i live
      cases got
      cases eff
      unfold Advanced
      rw [heap,pos]
      refine ⟨rfl,.counts ⟨⟨?_,mid.key,mid.cfg⟩,mid.width⟩ rfl ⟨valid,live⟩ rfl⟩
      intro q
      refine Eq.trans ?_ (mid.im q)
      cases q <;> rfl
    contradiction
  rename_i bad
  cases got
  cases eff
  exfalso
  rcases ok with all|tail
  · exact bad all.1.1
  rw [pos] at tail
  exact bad_width (by rw [heap]; rfl) tail

theorem branch (fr : ReadyFrame x base mem) (ok : Regular x)
    (val : mem (.localSlot 7) = successDims x.counts)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 4 mem s r) :
    Advanced x base 0 4 r := by
  rw [← overwrite val] at ran
  cases ran
  refine ⟨rfl,.branch ⟨⟨?_,fr.key,fr.cfg⟩,fr.width⟩ rfl ok rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem tested_dims (fr : ReadyFrame x base mem) (ok : Regular x)
    (val : mem (.localSlot 6) = tested x)
    (ran : block h cleanup method (raw method 6) mem s = some r) :
    Advanced x base 0 6 r := by
  rw [← overwrite val] at ran
  cases ran
  refine ⟨rfl,.tested₀ ⟨⟨?_,fr.key,fr.cfg⟩,fr.width⟩ rfl ok rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

theorem extracted (fr : ReadyFrame x base mem) (ok : Regular x)
    (val : mem (.localSlot 6) = tested x)
    (ran : block h cleanup method (raw method 7) mem s = some r) :
    Advanced x base 0 7 r := by
  rw [← overwrite val] at ran
  cases ran
  refine ⟨rfl,.gather ⟨⟨?_,fr.key,fr.cfg⟩,fr.width⟩ rfl ok rfl⟩
  intro q
  refine Eq.trans ?_ (fr.im q)
  cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGeometryStart
